import ProductionWirelessChunkProof
import ProductionWirelessNormalizationProof

open Aeneas Aeneas.Std Result WP m_bus_parser m_bus_parser.wireless_mbus_link_layer

namespace ProductionWirelessHeaderIntegrity

def headerIntegrity (bytes : List U8) : Prop :=
  12 ≤ bytes.length ∧ WirelessCrc.checksum (bytes.take 10) =
    BitVec.fromBEBytes [bytes[10]!.bv, bytes[11]!.bv]

private theorem crc_returns (data : Slice U8) :
    ∃ crc, crc16_en13757 data = ok crc ∧ crc.bv = WirelessCrc.checksum data.val := by
  have checked := WirelessCrc.crc_correct data
  generalize returned : crc16_en13757 data = output at checked
  cases output with
  | vis effect next => exact False.elim ((spec_vis effect next).mp checked)
  | div => exact False.elim (spec_div.mp checked)
  | ret crc => exact ⟨crc, rfl, (spec_ok crc).mp checked⟩

private theorem atIndex (slice : Slice U8) (index : Usize) (inside : index.val < slice.length) :
    slice.index_usize index = ok slice.val[index.val]! := by
  simp [Slice.index_usize, List.getElem?_eq_getElem inside, getElem!_pos slice.val index.val inside]

theorem successful_header (data : Slice U8)
    (assumeTrue : m_bus_parser.core.intrinsics.assume true = ok ())
    (accepted : validate_format_a_header data = ok (some ())) :
    headerIntegrity data.val := by
  unfold validate_format_a_header at accepted
  by_cases long : 12 ≤ data.val.length
  · have enough : (10#usize : Usize).val ≤ data.length := by scalar_tac
    have crcEnough : (12#usize : Usize).val ≤ data.length := long
    have bounds : (10#usize : Usize) ≤ 12#usize := by scalar_tac
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
      core.slice.index.SliceIndexRangeUsizeSlice.get, enough, bounds, crcEnough, and_self,
      ↓reduceIte, bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch] at accepted
    let header := Slice.from (data.val.take 10) (by simp)
    let check := Slice.from ((data.val.drop 10).take 2) (by simp; scalar_tac)
    change Std.bind (crc16_en13757 header) _ = _ at accepted
    obtain ⟨crc, returned, value⟩ := crc_returns header
    rw [returned, bind_ok] at accepted
    have count : check.length = 2 := by
      simp [check, Slice.length]
      omega
    have checksumByte (index : Nat) (fits : index < 2) :
        check.val[index]! = data.val[10 + index]! := by
      rw [show check.val = (data.val.drop 10).take 2 from Slice.from_val _ _]
      rw [getElem!_pos ((data.val.drop 10).take 2) index (show index < ((data.val.drop 10).take 2).length by simp; omega)]
      rw [getElem!_pos data.val (10 + index) (show 10 + index < data.val.length by omega)]
      simp only [List.getElem_take, List.getElem_drop]
    have first : check.index_usize 0#usize = ok data.val[10]! := by
      rw [atIndex check 0#usize (by scalar_tac)]
      exact congrArg ok (checksumByte 0 (by omega))
    have second : check.index_usize 1#usize = ok data.val[11]! := by
      rw [atIndex check 1#usize (by scalar_tac)]
      exact congrArg ok (checksumByte 1 (by omega))
    change Std.bind (check.index_usize 0#usize) _ = _ at accepted
    rw [first, bind_ok] at accepted
    change Std.bind (check.index_usize 1#usize) _ = _ at accepted
    rw [second, bind_ok] at accepted
    let expected := core.num.U16.from_be_bytes (Array.make 2#usize [data.val[10]!, data.val[11]!])
    have correct : crc = expected := by
      by_contra unmatched
      simp only [lift, bind_ok] at accepted
      change (if (crc != expected) = true then ok none else _) = _ at accepted
      have differs : (crc != expected) = true := by simpa using unmatched
      simp [differs] at accepted
    refine ⟨long, ?_⟩
    rw [← show header.val = data.val.take 10 from Slice.from_val _ _, ← value, correct]
    rfl
  · by_cases ten : 10 ≤ data.val.length
    · simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
        core.slice.index.SliceIndexRangeUsizeSlice.get, ten, long, Slice.length,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
        TrustedRustStdModel.option_never_discriminant_zero, assumeTrue] at accepted
    · simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
        ten, Slice.length, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
        TrustedRustStdModel.option_never_discriminant_zero, assumeTrue] at accepted

theorem validated_strip (data buffer : Slice U8)
    (assumeTrue : m_bus_parser.core.intrinsics.assume true = ok ())
    (capacity : data.val.length ≤ buffer.val.length)
    (valid : validate_format_a_header data = ok (some ())) :
    ∃ normalized written,
      normalized.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
      written.val = normalized.val ++ buffer.val.drop normalized.val.length ∧
      mbus_data.normalized_wireless_frame data buffer = (do
        let decoded ← ProductionWirelessNormalization.attempt false normalized
        ok (ProductionWirelessNormalization.outcome normalized written decoded)) :=
  ProductionWirelessNormalization.stripped data buffer ProductionWirelessChunk.payload
    ProductionWirelessChunk.chunk_law ProductionWirelessChunk.payload_empty
    ProductionWirelessChunk.payload_bounded capacity (successful_header data assumeTrue valid).1 valid

#print axioms successful_header
#print axioms validated_strip

end ProductionWirelessHeaderIntegrity
