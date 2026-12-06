import Mode13RecordOnAccess

open Aeneas Aeneas.Std Result WP m_bus_application_layer.m_bus_core
open m_bus_application_layer.m_bus_core.decryption.mode13

namespace ProductionMode13Records

abbrev RecordResult := core.result.Result Unit Mode13Error

private def channel : TlsContentType → Bool
  | .ChannelRequest => true
  | _ => false

def validate (wire : List U8) (request : Bool) : RecordResult :=
  if wire.isEmpty then .Ok ()
  else
    match parsed : ProductionTlsRecord.expected wire with
    | .Err error => .Err error
    | .Ok record =>
      if request != channel record.contentType || (request && !record.remaining.isEmpty) then
        .Err .InvalidConfiguration
      else
        have _shorter := ProductionTlsRecord.remaining_shorter wire record parsed
        validate record.remaining request
termination_by wire.length

private theorem eq_channel (content : TlsContentType) :
    TlsContentType.Insts.CoreCmpPartialEqTlsContentType.eq content .ChannelRequest =
      ok (channel content) := by
  cases content <;> simp [TlsContentType.Insts.CoreCmpPartialEqTlsContentType.eq,
    TlsContentType.read_discriminant, channel]

theorem validation_exact (data : Slice U8) (request : Bool) :
    proof_validate_tls_records data request = ok (validate data.val request) := by
  rw [proof_validate_tls_records.eq_def, validate.eq_def]
  by_cases empty : data.val = []
  · simp [core.slice.Slice.is_empty, empty]
  · have size : data.length ≠ 0 := by simpa [Slice.length] using empty
    simp only [core.slice.Slice.is_empty, bind_ok, size, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.isEmpty_iff, empty]
    have checked := ProductionTlsRecord.exact data
    generalize parsed : parse_record data = result at checked ⊢
    cases result using Result.cases with
    | div => simp at checked
    | vis e k => simp at checked
    | ret content =>
      rw [spec_ok] at checked
      cases content with
      | Err error =>
        simp [ProductionTlsRecord.fields] at checked
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        split <;> simp_all
      | Ok pair =>
        obtain ⟨record, rest⟩ := pair
        have matched := checked.symm
        simp only [ProductionTlsRecord.fields] at matched
        have smaller : rest.val.length < data.val.length :=
          ProductionTlsRecord.remaining_shorter _ _ matched
        have again := validation_exact rest request
        conv =>
          rhs
          congr
          rw [show (match parsed : ProductionTlsRecord.expected data.val with
            | .Err error => .Err error
            | .Ok record =>
              if (request != channel record.contentType || request && !record.remaining.isEmpty) = true then
                .Err .InvalidConfiguration
              else validate record.remaining request) =
            (if (request != channel record.content_type || request && !rest.val.isEmpty) = true then
              .Err .InvalidConfiguration
            else validate rest.val request) by split <;> simp_all]
        cases request <;> cases same : channel record.content_type <;> simp_all [
          core.result.Result.Insts.CoreOpsTry.branch, eq_channel, Slice.length]
        split <;> simp_all

termination_by data.val.length

#print axioms validation_exact

end ProductionMode13Records
