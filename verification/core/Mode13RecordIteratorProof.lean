import Mode13RecordIterator

open Aeneas Aeneas.Std Result m_bus_core.decryption.mode13

private abbrev RecordResult :=
  core.result.Result (TlsRecord × Slice U8) Mode13Error

private def recordOption : RecordResult → Option (TlsRecord × Slice U8)
  | .Ok decoded => some decoded
  | .Err _ => none

theorem mode13_records_bytes (payload : Mode13Payload) :
    (do
      let records ← Mode13Payload.impl.records payload
      let bytes ← payload.encoded_records
      ok (records.remaining, bytes)) = ok (payload.records, payload.records) := by
  simp [Mode13Payload.impl.records, Mode13Payload.encoded_records]

theorem mode13_channel_request_flag (payload : Mode13Payload) :
    payload.is_channel_request = ok payload.channel_request := rfl

theorem mode13_cipher_suite_key_len (suite : TlsCipherSuite) :
    suite.key_len = ok (match suite with
      | .EcdheEcdsaAes128GcmSha256 => 16#usize
      | .EcdheEcdsaAes256GcmSha384 => 32#usize) := by
  cases suite <;> rfl

theorem mode13_iterator_step (state : TlsRecords) (parsed : RecordResult)
    (input : parse_record state.remaining = ok parsed)
    (resultToOption : m_bus_core.core.result.Result.ok parsed = ok (recordOption parsed))
    (optionResidual :
      m_bus_core.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual TlsRecord none =
        ok none) :
    TlsRecords.Insts.CoreIterTraitsIteratorIteratorTlsRecord.next state =
      ok (match parsed with
        | .Ok (record, rest) => (some record, { remaining := rest })
        | .Err _ => (none, state)) := by
  rcases parsed with ⟨⟨record, rest⟩⟩ | ⟨error⟩ <;>
    simp [TlsRecords.Insts.CoreIterTraitsIteratorIteratorTlsRecord.next, input,
      resultToOption, recordOption, m_bus_core.core.option.Option.Insts.CoreOpsTry_traitTry.branch, optionResidual]

#print axioms mode13_records_bytes
#print axioms mode13_channel_request_flag
#print axioms mode13_cipher_suite_key_len
#print axioms mode13_iterator_step
