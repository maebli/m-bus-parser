import PreflightRecords

open Aeneas Aeneas.Std Result WP m_bus_core.decryption.mode13

namespace ProductionTlsRecordCipher

abbrev Decrypted := core.result.Result Usize Mode13Error × Slice U8
abbrev CipherResult := core.result.Result Unit Mode13Error × Slice U8

def recordBytes (record : TlsRecord) (rest : List U8) : ProductionTlsRecord.RecordBytes :=
  ⟨record.content_type, record.version.val, record.payload.val, record.encoded.val, rest⟩

def expected
    (cipher : ProductionTlsRecord.RecordBytes → TlsSession → U64 → Slice U8 → Result CipherResult)
    (wire : List U8) (tls : TlsSession) (target : Slice U8) (total offset index : Usize) :
    Result Decrypted :=
  match parsed : ProductionTlsRecord.expected wire with
  | .Err _ => ok (.Ok total, target)
  | .Ok record =>
    let _shorter := ProductionTlsRecord.remaining_shorter wire record parsed
    if valid : record.payload.length ≤ Usize.max then do
      let amount ← (Slice.from record.payload valid).len - 24#usize
      let sequence ← tls.sequence_number + UScalar.cast .U64 index
      let stop ← offset + amount
      let (dest, writeback) ← core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice U8) target ⟨offset, stop⟩
      let (outcome, updated) ← cipher record tls sequence dest
      match outcome with
      | .Err error => ok (.Err error, writeback updated)
      | .Ok _ =>
        let next ← index + 1#usize
        expected cipher record.remaining tls (writeback updated) total stop next
    else fail .panic
termination_by wire.length

theorem exact
    (cipher : ProductionTlsRecord.RecordBytes → TlsSession → U64 → Slice U8 → Result CipherResult)
    (cipher_contract : ∀ record rest tls sequence dest,
      decrypt_record record tls sequence dest = cipher (recordBytes record rest) tls sequence dest)
    (wire : Slice U8) (tls : TlsSession) (target : Slice U8) (total offset index : Usize) :
    proof_decrypt_remaining wire tls target total offset index =
      expected cipher wire.val tls target total offset index := by
  rw [proof_decrypt_remaining.eq_def, expected.eq_def]
  have parsed := ProductionTlsRecord.exact wire
  generalize eq : parse_record wire = checked at parsed ⊢
  cases checked using Result.cases with
  | div => simp at parsed
  | vis _ _ => simp at parsed
  | ret checked =>
    rw [spec_ok] at parsed
    cases checked with
    | Err error =>
      simp [ProductionTlsRecord.fields] at parsed
      simp only [bind_ok]
      split <;> simp_all
    | Ok pair =>
      obtain ⟨record, rest⟩ := pair
      have resolved : ProductionTlsRecord.expected wire.val = .Ok (recordBytes record rest.val) := parsed.symm
      have shorter := ProductionTlsRecord.remaining_shorter wire.val (recordBytes record rest.val) resolved
      simp only [bind_ok]
      conv =>
        rhs
        tactic =>
          split
          · rename_i error mismatch
            simp_all
          · rename_i fields matched
            rw [resolved] at matched
            cases matched
            rfl
      have limit : record.payload.val.length ≤ Usize.max := Slice.length_ineq record.payload
      have len_eq : (Slice.from record.payload.val limit).len = record.payload.len := by
        apply UScalar.eq_of_val_eq
        simp [Slice.len]
      simp only [recordBytes, limit, dite_eq_left, len_eq, lift, bind_ok]
      change (do
        let length ← record.payload.len - 24#usize
        let sequence ← tls.sequence_number + UScalar.cast .U64 index
        let stop ← offset + length
        let (dest, writeback) ← core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice U8) target ⟨offset, stop⟩
        let (result, changed) ← decrypt_record record tls sequence dest
        match result with
        | .Ok _ => do
          let next ← index + 1#usize
          proof_decrypt_remaining rest tls (writeback changed) total stop next
        | .Err error => ok (core.result.Result.Err error, writeback changed)) = _
      simp only [cipher_contract record rest.val]
      congr 1
      funext length
      congr 1
      funext sequence
      congr 1
      funext stop
      congr 1
      funext indexed
      obtain ⟨dest, writeback⟩ := indexed
      congr 1
      funext encrypted
      obtain ⟨outcome, updated⟩ := encrypted
      cases outcome with
      | Err error => rfl
      | Ok val =>
        change (do let next ← index + 1#usize
                   proof_decrypt_remaining rest tls (writeback updated) total stop next) =
          (do let next ← index + 1#usize
              expected cipher rest.val tls (writeback updated) total stop next)
        congr 1
        funext next
        exact exact cipher cipher_contract rest tls (writeback updated) total stop next
termination_by wire.val.length

#print axioms exact

end ProductionTlsRecordCipher
