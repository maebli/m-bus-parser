import PreflightRecords

open Aeneas Aeneas.Std Result WP m_bus_core.decryption.mode13

namespace ProductionTlsPreflight

abbrev Measure := core.result.Result (Usize × U64) Mode13Error
abbrev Decrypted := core.result.Result Usize Mode13Error × Slice U8

def measure (wire : List U8) (total : Usize) (count : U64) : Measure :=
  match parsed : ProductionTlsRecord.expected wire with
  | .Err _ => .Ok (total, count)
  | .Ok record =>
    match record.contentType with
    | .ApplicationData =>
      if h : record.payload.length ≤ Usize.max then
        match Usize.checked_sub ((Slice.from record.payload h).len) 24#usize with
        | none => .Err .InvalidDataLength
        | some length =>
          if length > 16384#usize then .Err .InvalidDataLength
          else
            match Usize.checked_add total length with
            | none => .Err .InvalidDataLength
            | some nextTotal =>
              match U64.checked_add count 1#u64 with
              | none => .Err .SequenceNumberOverflow
              | some nextCount =>
                have _shorter := ProductionTlsRecord.remaining_shorter wire record parsed
                measure record.remaining nextTotal nextCount
      else .Err .InvalidDataLength
    | _ => .Err .NotApplicationData
termination_by wire.length

def requiredKeyBytes : TlsCipherSuite → Nat
  | .EcdheEcdsaAes128GcmSha256 => 16
  | .EcdheEcdsaAes256GcmSha384 => 32

private def applicationData : TlsContentType → Bool
  | .ApplicationData => true
  | _ => false

private theorem is_application_data (content : TlsContentType) :
    core.cmp.PartialEq.ne.trait_default TlsContentType.Insts.CoreCmpPartialEqTlsContentType
      content .ApplicationData = ok (!applicationData content) := by
  cases content <;> simp [TlsContentType.Insts.CoreCmpPartialEqTlsContentType.eq,
    TlsContentType.read_discriminant, core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default, applicationData]

set_option linter.unusedSimpArgs false in
theorem measure_exact (remaining : Slice U8) (total : Usize) (count : U64) :
    proof_measure remaining total count = ok (measure remaining.val total count) := by
  rw [proof_measure.eq_def, measure.eq_def]
  have checked := ProductionTlsRecord.exact remaining
  generalize parse : parse_record remaining = result at checked ⊢
  cases result using Result.cases with
  | div => simp at checked
  | vis e k => simp at checked
  | ret result =>
    rw [spec_ok] at checked
    cases result with
    | Err error =>
      simp [ProductionTlsRecord.fields] at checked
      simp only [bind_ok]
      split <;> simp_all
    | Ok pair =>
      obtain ⟨record, rest⟩ := pair
      have equal := checked.symm
      simp only [ProductionTlsRecord.fields] at equal
      have shorter : rest.val.length < remaining.val.length :=
        ProductionTlsRecord.remaining_shorter _ _ equal
      simp only [bind_ok]
      conv =>
        rhs
        congr
        tactic =>
          split
          · rename_i error mismatch
            simp_all
          · rename_i fields matched
            rw [equal] at matched
            cases matched
            rfl
      have limit : record.payload.val.length ≤ Usize.max := Slice.length_ineq record.payload
      have unfoldLen : record.payload.len = (Slice.from record.payload.val limit).len := by apply UScalar.eq_of_val_eq; simp [Slice.len]
      cases content : record.content_type <;> simp [content, is_application_data, applicationData, lift, limit, unfoldLen]
      split <;> simp_all
      split <;> simp_all
      split <;> simp_all
      split <;> simp_all
      exact measure_exact rest _ _
termination_by remaining.val.length

private def wiped (target : Slice U8) : Slice U8 :=
  Slice.from (List.replicate target.val.length 0#u8) (by simp)

private theorem fill_exact (target : Slice U8) :
    core.slice.Slice.fill core.clone.CloneU8 target 0#u8 = ok (wiped target) := by
  have filled := core.slice.Slice.fill.spec core.clone.CloneU8 target 0#u8 (by
    simp [spec_ok])
  cases result : core.slice.Slice.fill core.clone.CloneU8 target 0#u8 using Result.cases
  · simp [result, spec_ok] at filled
    obtain ⟨_, bytes⟩ := filled
    congr
    apply Slice.ext
    simpa [wiped] using bytes
  · simp [result] at filled
  · simp [result] at filled

def expected (decryptRecords : Mode13Payload → TlsSession → Slice U8 → Usize → Result Decrypted)
    (payload : Mode13Payload) (session : TlsSession) (output : Slice U8) : Result Decrypted := do
  if session.key.val.length ≠ requiredKeyBytes session.cipher_suite then
    ok (.Err .InvalidKeyLength, output)
  else
    match measure payload.records.val 0#usize 0#u64 with
    | .Err error => ok (.Err error, output)
    | .Ok (total, count) =>
      let finalOffset ← count - 1#u64
      if (U64.checked_add session.sequence_number finalOffset).isNone then
        ok (.Err .SequenceNumberOverflow, output)
      else if total.val ≤ output.val.length then
        let dest := Slice.from (output.val.take total.val)
          (by simp)
        let (outcome, changed) ← decryptRecords payload session dest total
        let writeback := fun (finalBytes : Slice U8) =>
          if finalBytes.val.length = total.val then Slice.from (output.val.setSlice! 0 finalBytes.val) (by simp)
          else output
        match outcome with
        | .Ok _ => ok (outcome, writeback changed)
        | .Err _ => ok (outcome, writeback (wiped changed))
      else ok (.Err .InvalidDataLength, output)

set_option linter.unusedSimpArgs false in
theorem public_exact
    (decryptRecords : Mode13Payload → TlsSession → Slice U8 → Usize → Result Decrypted)
    (record_cipher_contract : Mode13Payload.proof_decrypt_records = decryptRecords)
    (payload : Mode13Payload) (session : TlsSession) (output : Slice U8) :
    payload.decrypt_into session output = expected decryptRecords payload session output := by
  unfold Mode13Payload.decrypt_into expected
  rw [record_cipher_contract]
  cases suite : session.cipher_suite <;>
    simp [suite, TlsCipherSuite.key_len, requiredKeyBytes, Slice.len, measure_exact]
  all_goals
    split <;> try simp_all
  all_goals
    split <;> simp_all [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  all_goals
    rename_i result _
    rcases result with ⟨total, count⟩
    simp [lift, core.option.Option.is_none, core.slice.Slice.get_mut,
      core.slice.index.SliceIndexRangeToUsizeSlice.get_mut]
    split <;> simp_all [fill_exact, bind_ok]; rfl

theorem writeback_exact
    (decryptRecords : Mode13Payload → TlsSession → Slice U8 → Usize → Result Decrypted)
    (record_cipher_contract : Mode13Payload.proof_decrypt_records = decryptRecords)
    (payload : Mode13Payload) (session : TlsSession) (output : Slice U8)
    (total : Usize) (count offset nextSequence : U64)
    (key : session.key.val.length = requiredKeyBytes session.cipher_suite)
    (measured : measure payload.records.val 0#usize 0#u64 = .Ok (total, count))
    (offset_ok : count - 1#u64 = ok offset)
    (sequence_ok : U64.checked_add session.sequence_number offset = some nextSequence)
    (fits : total.val ≤ output.val.length)
    (outcome : core.result.Result Usize Mode13Error) (changed : Slice U8)
    (cipher_result : decryptRecords payload session
      (Slice.from (output.val.take total.val) (by simp)) total = ok (outcome, changed))
    (preserves_width : changed.val.length = total.val) :
    payload.decrypt_into session output = ok (outcome,
      Slice.from ((match outcome with
        | .Ok _ => changed.val
        | .Err _ => List.replicate total.val 0#u8) ++ output.val.drop total.val) (by
          cases outcome <;> simp [preserves_width, Nat.add_sub_of_le fits])) := by
  rw [public_exact decryptRecords record_cipher_contract]
  simp [expected, key, measured, offset_ok, sequence_ok, fits, cipher_result]
  cases outcome <;>
    simp [wiped, preserves_width, List.setSlice!, Nat.min_eq_left fits]
  have full : changed.val.take total.val = changed.val := by rw [← preserves_width, List.take_length]
  simp [full]

#print axioms writeback_exact
#print axioms measure_exact
#print axioms public_exact

end ProductionTlsPreflight
