import FormatAValidationMath
import ProductionFormatACrcProof

open Aeneas Aeneas.Std Result WP wireless_mbus_link_layer FormatAValidationMath

namespace ActualFormatAValidator

noncomputable abbrev residual := wireless_mbus_link_layer.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual

def SplitLastChunkLaw : Prop := ∀ (block : Slice U8),
  spec (wireless_mbus_link_layer.core.slice.Slice.split_last_chunk 2#usize block)
    (fun result => result.elim (block.val.length < 2)
      (fun pair => 2 ≤ block.val.length ∧
        pair.1.val = block.val.take (block.val.length - 2) ∧
        pair.2.val = block.val.drop (block.val.length - 2)))

private theorem word_value (high low : U8) :
    (core.num.U16.from_be_bytes (Array.make 2#usize [high, low])).val =
      256 * high.val + low.val := by
  change (BitVec.fromBEBytes [high.bv, low.bv]).toNat = _
  have bytes (hi lo : BitVec 8) : BitVec.fromBEBytes [hi, lo] = hi ++ lo := by
    simp [BitVec.fromBEBytes]
    change lo.setWidth 16 ||| ((hi ||| (0#8 <<< 8)).setWidth 16 <<< 8) = hi ++ lo
    simpa [BitVec.or_comm] using (BitVec.setWidth_append_eq_shiftLeft_setWidth_or
      (w'' := 16) (b := hi) (b' := lo)).symm
  rw [bytes, BitVec.toNat_append_eq_mul_add]
  simp [Nat.mul_comm]

private theorem compare (actual : U16) (high low : U8) :
    actual = core.num.U16.from_be_bytes (Array.make 2#usize [high, low]) ↔
      [high.val, low.val] = crcOctets actual.bv := by
  have highBound : high.val < 256 := by scalar_tac
  have lowBound : low.val < 256 := by scalar_tac
  rw [crcOctets]
  change _ ↔ [high.val, low.val] = [actual.val / 256, actual.val % 256]
  constructor
  · intro h
    have value : actual.val = 256 * high.val + low.val := h ▸ word_value high low
    rw [value]
    congr <;> omega
  · intro h
    apply UScalar.eq_of_val_eq
    rw [word_value]
    simp only [List.cons.injEq] at h
    omega

private theorem crc_array (actual : U16) (crc : Array U8 2#usize) :
    actual = core.num.U16.from_be_bytes crc ↔ crc.val.map UScalar.val = crcOctets actual.bv := by
  have two : crc.val.length = 2 := by scalar_tac
  obtain ⟨high, low, data⟩ : ∃ a b, crc.val = [a, b] := by
    generalize h : crc.val = bytes at two ⊢
    rcases bytes with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp_all
  have array : crc = Array.make 2#usize [high, low] := by
    apply Aeneas.Std.Array.ext
    simpa using data
  rw [array]
  simpa using compare actual high low

private theorem getPrefix (data : Slice U8) (i : Usize) (fit : i.val ≤ data.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) data ⟨i⟩ =
      ok (some (Slice.from (data.val.take i.val) (by scalar_tac))) := by
  change core.slice.index.SliceIndexRangeToUsizeSlice.get ⟨i⟩ data = _
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.get
  rw [ite_eq_left fit]
  simp [List.slice]

private theorem suffix (data : Slice U8) (i : Usize) (fit : i.val ≤ data.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) data ⟨i⟩ =
      ok (some (data.drop i)) := by
  change core.slice.index.SliceIndexRangeFromUsizeSlice.get ⟨i⟩ data = _
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.get
  rw [ite_eq_left fit]

private theorem tail_correct (splitLast : SplitLastChunkLaw) (noneResidual : residual Unit none = ok none)
    (data : Slice U8) :
    validate_format_a_blocks data ⦃ result =>
      result = checkBlocks WirelessCrc.checksum (chunks18 data.val) ⦄ := by
  rw [validate_format_a_blocks.eq_def, chunks18]
  by_cases empty : data.val = []
  · simp [core.slice.Slice.is_empty, empty, checkBlocks, spec_ok]
  have count : data.val.length ≠ 0 := by simpa using empty
  have notEmpty : core.slice.Slice.is_empty data = ok false := by
    simp [core.slice.Slice.is_empty, count]
  rw [notEmpty]
  simp only [Aeneas.Std.bind_ok, Bool.false_eq_true, ↓reduceIte, empty, _root_.dite_false]
  let width := if data.val.length < 18 then data.len else 18#usize
  have numeric : width.val = min 18 data.val.length := by
    unfold width
    split <;> scalar_tac
  have widthExpr : (if data.len < 18#usize then ok data.len else ok 18#usize) = ok width := by
    unfold width
    by_cases h : data.val.length < 18
    · have h' : data.len < 18#usize := by scalar_tac
      simp [h, h']
    · have h' : ¬ data.len < 18#usize := by scalar_tac
      simp [h, h']
  have fits : width.val ≤ data.length := by rw [numeric]; exact Nat.min_le_right _ _
  have less : (data.drop width).val.length < data.val.length := by
    simp [Slice.drop, numeric]
    omega
  rw [widthExpr, Aeneas.Std.bind_ok, getPrefix data width fits]
  simp only [wireless_mbus_link_layer.core.option.Option.Insts.CoreOpsTry_traitTry.branch, Aeneas.Std.bind_ok]
  let block := Slice.from (data.val.take width.val) (by scalar_tac)
  have blockExact : block.val = data.val.take 18 := by
    simp only [block, Slice.from_val, numeric]
    by_cases small : 18 ≤ data.val.length
    · rw [Nat.min_eq_left small]
    · rw [Nat.min_eq_right (by omega)]
      rw [List.take_length, List.take_of_length_le (by omega)]
  have restExact : (data.drop width).val = data.val.drop 18 := by
    simp only [Slice.drop, Slice.from_val, numeric]
    by_cases small : 18 ≤ data.val.length
    · rw [Nat.min_eq_left small]
    · rw [Nat.min_eq_right (by omega)]
      rw [List.drop_eq_nil_of_le (Nat.le_refl _), List.drop_eq_nil_of_le (by omega)]
  apply spec_bind (splitLast block)
  intro result splitSpec
  cases result with
  | none =>
    change block.val.length < 2 at splitSpec
    have short : (data.val.take 18).length < 2 := by rwa [blockExact] at splitSpec
    simp only [Aeneas.Std.bind_ok, noneResidual, checkBlocks, checkBlock, ite_eq_left short, spec_ok]
    rfl
  | some pair =>
    obtain ⟨payload, crc⟩ := pair
    change 2 ≤ block.val.length ∧ payload.val = block.val.take (block.val.length - 2) ∧
      crc.val = block.val.drop (block.val.length - 2) at splitSpec
    obtain ⟨long, payloadEq, crcEq⟩ := splitSpec
    rw [blockExact] at long payloadEq crcEq
    simp only [Aeneas.Std.bind_ok]
    apply spec_bind (WirelessCrc.crc_correct payload)
    intro actual checked
    have eqCrc : actual = core.num.U16.from_be_bytes crc ↔
        ((data.val.take 18).drop ((data.val.take 18).length - 2)).map UScalar.val =
          crcOctets (WirelessCrc.checksum ((data.val.take 18).take ((data.val.take 18).length - 2))) := by
      rw [crc_array, crcEq, checked, payloadEq]
    by_cases same : actual = core.num.U16.from_be_bytes crc
    · have good := eqCrc.mp same
      simp only [lift, Aeneas.Std.bind_ok, same, beq_self_eq_true, bne, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, suffix data width fits]
      rw [checkBlocks, checkBlock, ite_eq_right (not_lt.mpr long), ite_eq_left good]
      change validate_format_a_blocks (data.drop width) ⦃ result =>
        result = checkBlocks WirelessCrc.checksum (chunks18 (data.val.drop 18)) ⦄
      simpa only [restExact] using
        tail_correct splitLast noneResidual (data.drop width)
    · have wrong := mt eqCrc.mpr same
      rw [checkBlocks, checkBlock, ite_eq_right (not_lt.mpr long), ite_eq_right wrong]
      have different : actual.val ≠ (core.num.U16.from_be_bytes crc).val := fun h => same (UScalar.eq_of_val_eq h)
      simp [lift, different, spec_ok]
termination_by data.val.length
decreasing_by exact less

open scoped Classical in
set_option maxHeartbeats 1000000 in
theorem compatible_correct (splitLast : SplitLastChunkLaw)
    (noneResidual : residual Unit none = ok none) (data : Slice U8) :
    validate_format_a_header data ⦃ result => result = validateCompatible WirelessCrc.checksum data.val ⦄ := by
  by_cases long : 12 ≤ data.val.length
  · let declared := data.val[0]!
    have head : data.val.head? = some declared := by
      cases h : data.val <;> simp_all [declared]
    let header := Slice.from (data.val.take (10#usize : Usize).val) (by scalar_tac)
    let check := Slice.from ((data.val.drop 10).take 2) (by scalar_tac)
    have headerEq : header.val = data.val.take 10 := by simp [header]
    have checkEq : check.val = (data.val.drop 10).take 2 := Slice.from_val _ _
    have first : header.val[0]? = some declared := by
      simpa [headerEq, List.head?_eq_getElem?] using head
    have splitHeader :
        core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) data ⟨10#usize, 12#usize⟩ =
          ok (some check) := by
      change core.slice.index.SliceIndexRangeUsizeSlice.get ⟨10#usize, 12#usize⟩ data = _
      unfold core.slice.index.SliceIndexRangeUsizeSlice.get
      rw [ite_eq_left (show (10#usize : Usize) ≤ 12#usize ∧ (12#usize : Usize).val ≤ data.length by scalar_tac)]
      rfl
    unfold validate_format_a_header
    rw [getPrefix data 10#usize (by scalar_tac), Aeneas.Std.bind_ok]
    simp only [wireless_mbus_link_layer.core.option.Option.Insts.CoreOpsTry_traitTry.branch, Aeneas.Std.bind_ok, splitHeader]
    apply spec_bind (WirelessCrc.crc_correct header)
    intro actual crc
    have checkLen : check.val.length = 2 := by rw [checkEq]; simp; omega
    step
    step
    have checkBytes : check.val = [i1, i2] := by
      have two {bytes : List U8} (h : bytes.length = 2) : ∃ a b, bytes = [a, b] := by
        rcases bytes with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp_all
      obtain ⟨a, b, listEq⟩ := two checkLen
      have idx0 : check.val[0]? = some i1 := by
        rw [List.getElem?_eq_getElem (by omega)]
        exact congrArg some i1_post.symm
      have idx1 : check.val[1]? = some i2 := by
        rw [List.getElem?_eq_getElem (by omega)]
        exact congrArg some i2_post.symm
      rw [listEq] at idx0 idx1 ⊢
      simp_all
    have headMatches : actual = core.num.U16.from_be_bytes (Array.make 2#usize [i1, i2]) ↔
        matchesCrc WirelessCrc.checksum (data.val.take 10) ((data.val.drop 10).take 2) := by
      rw [compare, matchesCrc, ← checkEq, checkBytes, crc, headerEq]
      rfl
    by_cases equal : actual = core.num.U16.from_be_bytes (Array.make 2#usize [i1, i2])
    · have good := headMatches.mp equal
      simp only [lift, Aeneas.Std.bind_ok, equal, beq_self_eq_true, bne, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      step
      have firstIndex : i4 = declared := by
        apply Option.some.inj
        calc
          some i4 = header.val[0]? := by
            rw [List.getElem?_eq_getElem (by scalar_tac)]
            exact congrArg some i4_post
          _ = some declared := first
      step
      have declValue : declared_size.val = declared.val + 1 := by
        simpa [firstIndex, core.convert.num.FromUsizeU8.from_val_eq] using declared_size_post
      have headLength : header.len.val = 10 := by
        simp [headerEq, show 10 ≤ data.val.length by omega]
      have sub := Usize.checked_sub_bv_spec declared_size header.len
      cases reduced : Usize.checked_sub declared_size header.len with
      | none =>
        simp only [reduced] at sub
        have outside : ¬10 ≤ declared.val + 1 := by
          rw [declValue, headLength] at sub
          omega
        have expected : validateCompatible WirelessCrc.checksum data.val = some () := by
          unfold validateCompatible
          rw [ite_eq_left long, ite_eq_left good]
          exact ite_eq_right (fun accepted => outside accepted.1)
        simp [spec_ok, expected]
      | some payload =>
        simp only [reduced] at sub
        step
        step
        have ceilBound : i8.val ≤ 16 := by
          rw [i8_post, Nat.ceilDiv_eq_add_pred_div]
          have byteBound : declared.val < 256 := by scalar_tac
          have value := sub.2.1
          omega
        step; try scalar_tac
        have sum : result.val + i9.val ≤ Usize.max := by
          have byteBound : declared.val < 256 := by scalar_tac
          have usizeBound : 290 ≤ Usize.max := by scalar_tac
          omega
        apply spec_bind (Usize.add_spec sum)
        intro wire_size wire_size_post
        have wire : wire_size.val = wireSize (declared.val + 1) := by
          have value := sub.2.1
          simp only [wireSize]
          rw [Nat.ceilDiv_eq_add_pred_div] at i8_post
          omega
        have lower : 10 ≤ declared.val + 1 := by
          have := sub.1
          omega
        by_cases same : data.len = wire_size
        · have shape : data.val.length = wireSize (declared.val + 1) := by
            rw [← wire, ← same]; rfl
          rw [ite_eq_left same, suffix data 12#usize long]
          simp only [Aeneas.Std.bind_ok]
          apply spec_bind (tail_correct splitLast noneResidual (data.drop 12#usize))
          intro returned rest
          have expected : validateCompatible WirelessCrc.checksum data.val =
              checkBlocks WirelessCrc.checksum (chunks18 (data.drop 12#usize).val) := by
            unfold validateCompatible
            rw [ite_eq_left long, ite_eq_left good,
              ite_eq_left (show 10 ≤ declared.val + 1 ∧ data.val.length = wireSize (declared.val + 1) from ⟨lower, shape⟩)]
            simp [Slice.drop]
          rw [expected]
          cases returned with
          | none =>
            rw [Aeneas.Std.bind_ok]
            change spec (residual Unit none) _
            rw [noneResidual, spec_ok]
            exact rest
          | some result =>
            cases result
            rw [Aeneas.Std.bind_ok]
            change spec (ok (some ())) _
            exact (spec_ok _).mpr rest
        · have mismatch : data.val.length ≠ wireSize (declared.val + 1) := by
            intro shape
            exact same (UScalar.eq_of_val_eq (by simpa [wire] using shape))
          have expected : validateCompatible WirelessCrc.checksum data.val = some () := by
            unfold validateCompatible
            rw [ite_eq_left long, ite_eq_left good]
            exact ite_eq_right (fun accepted => mismatch accepted.2)
          simp [same, spec_ok, expected]
    · have wrong := mt headMatches.mpr equal
      have different : actual.val ≠ (core.num.U16.from_be_bytes (Array.make 2#usize [i1, i2])).val :=
        fun h => equal (UScalar.eq_of_val_eq h)
      simp [lift, different, spec_ok, validateCompatible, long, wrong]
  · have expected : validateCompatible WirelessCrc.checksum data.val = none := by
      simp [validateCompatible, long]
    rw [expected]
    unfold validate_format_a_header
    by_cases ten : 10 ≤ data.val.length
    · simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
        core.slice.index.SliceIndexRangeUsizeSlice.get, ten, long, Slice.length,
        wireless_mbus_link_layer.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        noneResidual, spec_ok]
    · simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
        ten, Slice.length, wireless_mbus_link_layer.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        noneResidual, spec_ok]

#print axioms compatible_correct

end ActualFormatAValidator
