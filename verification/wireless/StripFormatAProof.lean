import NormalizedBytesProof
import WirelessLinkProof

open Aeneas Aeneas.Std Result WP wireless_mbus_link_layer

namespace OmsFormatA

theorem strip_format_a_rejection (data output : Slice U8)
    (rejected : output.val.length < data.val.length ∨ headerValid data.val = false) :
    strip_format_a_crcs data output = ok (none, output) := by
  unfold strip_format_a_crcs
  cases rejected with
  | inl short =>
    have condition : output.len < data.len := by simpa [UScalar.lt_equiv, Slice.len] using short
    simp [condition]
  | inr invalid =>
    have header : valid_format_a_header data = ok false := by
      have correct := header_correct data
      rw [invalid] at correct
      cases h : valid_format_a_header data <;> simp_all [spec_ok]
    by_cases condition : output.len < data.len <;> simp [condition, header]

private theorem setSlice_prefix {base writtenPrefix chunk : List U8}
    (fits : writtenPrefix.length + chunk.length ≤ base.length) :
    (writtenPrefix ++ base.drop writtenPrefix.length).setSlice! writtenPrefix.length chunk =
      (writtenPrefix ++ chunk) ++ base.drop (writtenPrefix.length + chunk.length) := by
  simp only [List.setSlice!, List.length_append, List.length_drop]
  rw [show min chunk.length (writtenPrefix.length + (base.length - writtenPrefix.length) - writtenPrefix.length) =
    chunk.length by omega]
  simp [List.drop_append, List.drop_drop, List.append_assoc]

theorem strip_loop_correct (output : Slice U8) (length : Usize) (iter : FormatAChunks)
    (inside : length.val + (normalizedPayload iter.remaining.val).length ≤ output.val.length) :
    strip_format_a_crcs_loop output length iter ⦃ (written : Slice U8) (stop : Usize) =>
      let expected := output.val.take length.val ++ normalizedPayload iter.remaining.val
      stop.val = expected.length ∧ written.val = expected ++ output.val.drop expected.length ⦄ := by
  let expected := output.val.take length.val ++ normalizedPayload iter.remaining.val
  have fits : expected.length ≤ output.val.length := by simp [expected]; omega
  change _ ⦃ (written : Slice U8) (stop : Usize) =>
    stop.val = expected.length ∧ written.val = expected ++ output.val.drop expected.length ⦄
  unfold strip_format_a_crcs_loop
  apply loop.spec_decr_nat (fun (_, _, iter) => (normalizedPayload iter.remaining.val).length)
    (fun (written, stop, iter) => ∃ writtenPrefix : List U8,
      writtenPrefix.length = stop.val ∧ written.val = writtenPrefix ++ output.val.drop writtenPrefix.length ∧
      writtenPrefix ++ normalizedPayload iter.remaining.val = expected)
  · rintro ⟨written, stop, iter⟩ ⟨writtenPrefix, stopEq, writtenEq, expectedEq⟩
    unfold strip_format_a_crcs_loop.body
    apply spec_bind (next_chunk_correct iter)
    rintro ⟨item, next⟩ agrees
    cases item with
    | none =>
      have empty : iter.remaining.val = [] := agrees.1
      have prefixEq : writtenPrefix = expected := by simpa [empty, normalizedPayload_empty] using expectedEq
      simp [spec_ok, WP.uncurry', ← prefixEq, ← stopEq, writtenEq]
    | some chunk =>
      have bytes := agrees.2
      have progress : 0 < chunk.val.length := by cases h : chunk.val <;> simp_all [chunkAgrees]
      have chunkFits : writtenPrefix.length + chunk.val.length ≤ output.val.length := by
        have lengths := congrArg List.length expectedEq
        simp [bytes] at lengths
        omega
      have writtenLength : written.val.length = output.val.length := by
        simp [writtenEq]; omega
      step
      step
      step
      · scalar_tac
      step
      refine ⟨⟨writtenPrefix ++ chunk.val, ?_, ?_, ?_⟩, ?_⟩
      · simp [stopEq, length1_post]
      · rw [s_post2, Slice.setSlice!_val, s1_post, writtenEq, ← stopEq]
        simpa only [List.length_append] using setSlice_prefix chunkFits
      · simpa [bytes, List.append_assoc] using expectedEq
      · rw [bytes, List.length_append]; omega
  · refine ⟨output.val.take length.val, by simp; omega, ?_, rfl⟩
    simp [Nat.min_eq_left (show length.val ≤ output.val.length by omega)]

theorem strip_format_a_success (data output : Slice U8)
    (capacity : data.val.length ≤ output.val.length) (valid : headerValid data.val = true) :
    strip_format_a_crcs data output ⦃ (returned : Option (Slice U8)) (written : Slice U8) =>
      (∃ bytes, returned = some bytes ∧ bytes.val = normalizedFrame data.val) ∧
        written.val = normalizedFrame data.val ++ output.val.drop (normalizedFrame data.val).length ⦄ := by
  have long : 12 ≤ data.val.length := by simpa [headerValid] using (Bool.and_eq_true_iff.mp valid).1
  have enough : ¬ output.len < data.len := by scalar_tac
  unfold strip_format_a_crcs
  simp only [enough, ite_false]
  apply spec_bind (header_correct data)
  intro result isValid
  simp only [isValid, valid, ↓reduceIte]
  step
  step
  step
  step
  let rawPrefix := data.val.take 10
  let payload := normalizedPayload (data.val.drop 12)
  have prefixSize : rawPrefix.length = 10 := by simp [rawPrefix]; omega
  have payloadFits : payload.length ≤ data.val.length - 12 := by
    have size := normalizedPayload_length (data.val.drop 12)
    simp only [List.length_drop] at size
    exact (by omega : (normalizedPayload (data.val.drop 12)).length ≤ data.val.length - 12)
  have initial : (index_mut_back s2).val = rawPrefix ++ output.val.drop 10 := by
    rw [s_post2, s2_post, s1_post]
    change output.val.setSlice! 0 rawPrefix = _
    simp [List.setSlice!, prefixSize, Nat.min_eq_left (show 10 ≤ output.val.length by omega)]
  have initialSize : (index_mut_back s2).val.length = output.val.length := by
    simp [initial, prefixSize]; omega
  have inside : (10#usize : Usize).val + (normalizedPayload s3.val).length ≤
      (index_mut_back s2).val.length := by
    rw [initialSize, s3_post]
    scalar_tac
  apply spec_bind (strip_loop_correct _ _ _ inside)
  rintro ⟨before, stop⟩ ⟨stopEq, beforeEq⟩
  have front : (index_mut_back s2).val.take 10 = rawPrefix := by
    simpa only [initial, prefixSize] using List.take_left (l₁ := rawPrefix) (l₂ := output.val.drop 10)
  have stopSize : stop.val = 10 + payload.length := by
    simpa [front, s3_post, prefixSize, payload] using stopEq
  have tail : (index_mut_back s2).val.drop stop.val = output.val.drop stop.val := by
    rw [initial, List.drop_append, prefixSize]
    simp [List.drop_drop, stopSize, prefixSize]
  have copied : before.val = rawPrefix ++ payload ++ output.val.drop stop.val := by
    rw [← stopEq, tail] at beforeEq
    change before.val = (index_mut_back s2).val.take 10 ++ normalizedPayload s3.val ++ output.val.drop stop.val at beforeEq
    simpa only [front, s3_post] using beforeEq
  have beforeSize : before.val.length = output.val.length := by
    simp [copied, prefixSize, stopSize]; omega
  step as ⟨encoded, encodedEq, _⟩
  simp only [lift, bind_ok]
  step
  have castEq : UScalar.cast .U8 encoded =
      U8.ofNatCore ((9 + payload.length) % 256) (Nat.mod_lt _ (by decide)) := by
    apply UScalar.eq_of_val_eq
    simp only [UScalar.cast_val_eq, UScalarTy.numBits, U8.ofNatCore_val_eq]
    congr 1
    omega
  have finalSize : (normalizedFrame data.val).length = stop.val := by
    simp [normalizedFrame, stopSize, payload]
    omega
  have finalBytes : output3.val = normalizedFrame data.val ++ output.val.drop stop.val := by
    rw [output3_post, Slice.set_val_eq, copied, castEq]
    cases h : rawPrefix with
    | nil => simp [h] at prefixSize
    | cons first rest =>
      have restEq : rest = (data.val.drop 1).take 9 := by
        have eq := congrArg (List.drop 1) h
        simpa [rawPrefix, List.drop_take] using eq.symm
      simp [restEq, normalizedFrame, payload, List.append_assoc, Nat.min_eq_left (show 9 ≤ data.val.length - 1 by omega)]
  have finalBound : stop.val ≤ output3.length := by
    simp [finalBytes, finalSize]
  step
  have taken : s4.val = normalizedFrame data.val := by
    simpa [List.slice, finalBytes, ← finalSize] using s4_post
  simp [taken, finalBytes, finalSize]

theorem strip_format_a_correct (data output : Slice U8) :
    strip_format_a_crcs data output ⦃ (returned : Option (Slice U8)) (written : Slice U8) =>
      if data.val.length ≤ output.val.length ∧ headerValid data.val = true then
        (∃ bytes, returned = some bytes ∧ bytes.val = normalizedFrame data.val) ∧
          written.val = normalizedFrame data.val ++ output.val.drop (normalizedFrame data.val).length
      else returned = none ∧ written = output ⦄ := by
  by_cases accepted : data.val.length ≤ output.val.length ∧ headerValid data.val = true
  · simp only [accepted]
    exact strip_format_a_success data output accepted.1 accepted.2
  · have rejected : output.val.length < data.val.length ∨ headerValid data.val = false := by
      by_cases capacity : data.val.length ≤ output.val.length
      · right
        cases h : headerValid data.val <;> simp_all
      · exact Or.inl (by omega)
    simp [strip_format_a_rejection data output rejected, accepted, spec_ok, WP.uncurry']

#print axioms strip_format_a_rejection
#print axioms strip_loop_correct
#print axioms strip_format_a_success
#print axioms strip_format_a_correct

theorem writer_iterator_agree (data output : Slice U8) (count : Nat)
    (capacity : data.val.length ≤ output.val.length) :
    FormatAFrame.new data ⦃ candidate =>
      strip_format_a_crcs data output ⦃ (returned : Option (Slice U8)) (written : Slice U8) =>
        match candidate, returned with
        | none, none => written = output
        | some frame, some bytes => written.val = bytes.val ++ output.val.drop bytes.val.length ∧
          Std.bind frame.bytes (readBytes count) ⦃ fun (read, next) =>
            read = bytes.val.take count ∧ tracks next (bytes.val.drop count) ⦄
        | _, _ => False ⦄ ⦄ := by
  apply spec_mono (compatible_correct data)
  intro candidate decoded
  cases candidate with
  | none =>
    simp [strip_format_a_rejection data output (Or.inr decoded), spec_ok, WP.uncurry']
  | some frame =>
    obtain ⟨valid, same, size⟩ := decoded
    apply spec_mono (strip_format_a_success data output capacity valid)
    rintro ⟨returned, written⟩ ⟨⟨bytes, rfl, normalized⟩, suffix⟩
    change written.val = bytes.val ++ output.val.drop bytes.val.length ∧ _
    rw [normalized]
    refine ⟨suffix, ?_⟩
    subst data
    have header : 12 ≤ frame.data.val.length := by
      simpa [headerValid, Bool.and_eq_true] using (Bool.and_eq_true_iff.mp valid).1
    apply spec_bind (frame_bytes_correct frame header size)
    intro iterator tracked
    exact read_prefix count iterator _ tracked

#print axioms writer_iterator_agree

theorem strict_normalized_length (wire : List U8) (valid : wireValid wire = true) :
    (normalizedFrame wire).length = wire[0]!.val + 1 ∧ (normalizedFrame wire)[0]! = wire[0]! := by
  simp only [wireValid, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨headerFits, declaredFits⟩, _⟩, payload⟩ := valid
  have prefixSize : ((wire.drop 1).take 9).length = 9 := by simp; omega
  have counts := payload_accounting _ _ payload
  have removed := normalizedPayload_length (wire.drop 12)
  have suffixSize : (normalizedPayload (wire.drop 12)).length = wire[0]!.val - 9 := by omega
  have encoded : ((wire.drop 1).take 9).length + (normalizedPayload (wire.drop 12)).length = wire[0]!.val := by
    rw [prefixSize, suffixSize]
    omega
  have lengthByte : wire[0]!.val < 256 := by scalar_tac
  constructor
  · simp only [normalizedFrame, List.length_cons, List.length_append, encoded]
  · apply UScalar.eq_of_val_eq
    simp only [normalizedFrame, List.getElem!_cons_zero, U8.ofNatCore_val_eq, encoded, Nat.mod_eq_of_lt lengthByte]

theorem strict_normalized_ci_present (wire : List U8) (valid : wireValid wire = true) :
    ∃ ci : U8, (normalizedFrame wire)[10]? = some ci ∧ wire[12]? = some ci := by
  have size := wire_size wire valid
  have conditions := valid
  simp only [wireValid, Bool.and_eq_true, decide_eq_true_eq] at conditions
  have present : 12 < wire.length := by omega
  rw [normalized_ci_offset wire conditions.1.1.1, getElem?_pos wire 12 present]
  exact ⟨_, rfl, rfl⟩

noncomputable def stripAndDecode (data output : Slice U8) :
    Result (Option (core.result.Result WirelessFrame FrameError) × Slice U8) := do
  let (stripped, written) ← strip_format_a_crcs data output
  match stripped with
  | none => ok (none, written)
  | some bytes =>
    let decoded ← WirelessFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from bytes
    ok (some decoded, written)

theorem strict_strip_and_decode (data output : Slice U8) (frame : FormatAFrame)
    (accepted : FormatAFrame.new_strict data = ok (some frame)) (capacity : data.val.length ≤ output.val.length) :
    stripAndDecode data output ⦃ fun (returned, written) =>
      (∃ decoded, returned = some decoded ∧ WirelessLink.agrees (normalizedFrame data.val) decoded ∧
        ∀ expected actual, decoded ≠ .Err (.WrongLength expected actual)) ∧
      written.val = normalizedFrame data.val ++ output.val.drop (normalizedFrame data.val).length ∧
      (normalizedFrame data.val)[10]? = data.val[12]? ⦄ := by
  have valid := ((strict_exact data _).1 accepted).1
  have conditions := valid
  simp only [wireValid, Bool.and_eq_true, decide_eq_true_eq] at conditions
  obtain ⟨⟨⟨headerFits, declaredFits⟩, crc⟩, _⟩ := conditions
  have validHeader : headerValid data.val = true := by simp [headerValid, headerFits, crc]
  have normalized := strict_normalized_length data.val valid
  have nonempty : (normalizedFrame data.val).length ≠ 0 := by omega
  have nonsingleton : (normalizedFrame data.val).length ≠ 1 := by omega
  unfold stripAndDecode
  apply spec_bind (strip_format_a_success data output capacity validHeader)
  rintro ⟨returned, written⟩ ⟨⟨bytes, rfl, exactBytes⟩, buffer⟩
  apply spec_bind (WirelessLink.wireless_link_correct bytes)
  intro decoded agrees
  rw [exactBytes] at agrees
  have noLength : ∀ expected actual, decoded ≠ .Err (.WrongLength expected actual) := by
    rintro expected actual rfl
    simp only [WirelessLink.agrees, nonempty, nonsingleton, ↓reduceIte] at agrees
    exact agrees.2.1 (by rw [normalized.2, normalized.1])
  exact (spec_ok _).2 ⟨⟨decoded, rfl, agrees, noLength⟩, buffer, normalized_ci_offset data.val headerFits⟩

theorem strict_decoded_ci (wire : List U8) (frame : WirelessFrame) (valid : wireValid wire = true)
    (decoded : WirelessLink.agrees (normalizedFrame wire) (.Ok frame)) :
    frame.data.val.head? = if 10 < payloadEnd (normalizedFrame wire) then wire[12]? else none := by
  have length := (strict_normalized_length wire valid).1
  simp only [wireValid, Bool.and_eq_true, decide_eq_true_eq] at valid
  have headerFits := valid.1.1.1
  have declaredFits := valid.1.1.2
  have nonempty : (normalizedFrame wire).length ≠ 0 := by omega
  have nonsingleton : (normalizedFrame wire).length ≠ 1 := by omega
  simp only [WirelessLink.agrees, nonempty, nonsingleton, ↓reduceIte] at decoded
  rw [decoded.2.2.2.2, List.head?_take, List.head?_drop, normalized_ci_offset wire headerFits]
  split_ifs <;> first | rfl | omega

#print axioms strict_normalized_length
#print axioms strict_normalized_ci_present
#print axioms strict_strip_and_decode
#print axioms strict_decoded_ci

end OmsFormatA
