import ProductionMessagePublic

open Aeneas Aeneas.Std Result WP m_bus_application_layer application_message m_bus_core

namespace ProductionMessage

abbrev FirstLaw := ∀ data : Slice U8, core.slice.Slice.first data = ok data.val.head?

private def command (payload : Slice U8) (value : ApplicationPayload) :
    core.result.Result ApplicationPayload ApplicationLayerError :=
  if payload.val.isEmpty then .Ok value else .Err (.InvalidDataLength 0#usize payload.len)

private theorem command_payload (payload : Slice U8) :
    ApplicationMessage.proof_message_payload .Synchronize payload = ok (command payload .Command) ∧
    ApplicationMessage.proof_message_payload .RequestSelectedApplication payload = ok (command payload .Command) ∧
    ApplicationMessage.proof_message_payload .TransportOnly payload = ok (command payload .Command) ∧
    ApplicationMessage.proof_message_payload .RequestCompactFrame payload = ok (command payload .Command) ∧
    ApplicationMessage.proof_message_payload .RequestFormatFrame payload = ok (command payload .Command) ∧
    (∀ baud, ApplicationMessage.proof_message_payload (.SetBaudRate baud) payload =
      ok (command payload (.BaudRate baud))) := by
  rcases wire : payload.val with _ | ⟨head, rest⟩ <;>
    simp [wire, command, ApplicationMessage.proof_message_payload, require_length, UScalar.eq_equiv,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem drop_one (payload : Slice U8) (bound : 1 ≤ payload.val.length) :
    core.slice.index.SliceIndexRangeFromUsizeSlice.get { start := 1#usize } payload =
      ok (some (payload.drop 1#usize)) := by
  have nonempty : payload.val ≠ [] := by intro empty; simp [empty] at bound
  simp [core.slice.index.SliceIndexRangeFromUsizeSlice.get, nonempty]

private theorem diagnostic_payload (first : FirstLaw) (payload : Slice U8) :
    ApplicationMessage.proof_message_payload .ApplicationError payload =
      ok (.Ok (.Error (payload.val.head?.getD 0#u8) (payload.drop 1#usize))) ∧
    ApplicationMessage.proof_message_payload .Alarm payload =
      ok (.Ok (.Alarm payload.val.head? (payload.drop 1#usize))) := by
  rcases wire : payload.val with _ | ⟨head, rest⟩
  · simp [ApplicationMessage.proof_message_payload, ApplicationMessage.proof_payload_head, first, wire,
      core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
      core.option.Option.unwrap_or, lift]
    apply Slice.ext
    simp [Slice.drop, Array.to_slice, wire]
    rfl
  · have bound := drop_one payload (by simp [wire])
    simp [ApplicationMessage.proof_message_payload, ApplicationMessage.proof_payload_head, first, wire,
      core.slice.Slice.get, bound, core.option.Option.unwrap_or, lift]

def commonPayload (protocol : ApplicationProtocol) (payload : Slice U8) :
    core.result.Result ApplicationPayload ApplicationLayerError :=
  match protocol with
  | .Synchronize | .RequestSelectedApplication | .TransportOnly | .RequestCompactFrame | .RequestFormatFrame =>
    command payload .Command
  | .SetBaudRate baud => command payload (.BaudRate baud)
  | .ApplicationError => .Ok (.Error (payload.val.head?.getD 0#u8) (payload.drop 1#usize))
  | .Alarm => .Ok (.Alarm payload.val.head? (payload.drop 1#usize))
  | _ => .Ok (.External payload)

def Common (protocol : ApplicationProtocol) : Prop :=
  match protocol with
  | .Synchronize | .RequestSelectedApplication | .TransportOnly | .RequestCompactFrame | .RequestFormatFrame
  | .SetBaudRate _ | .ApplicationError | .Alarm
  | .ReadRam | .WriteRam | .StartCalibration | .ReadEeprom | .StartSoftwareTest | .LegacyHashProcedure _
  | .SelectedApplication | .NetworkLayer | .NetworkManagement => True
  | _ => False

theorem common_payload (first : FirstLaw) (protocol : ApplicationProtocol) (payload : Slice U8)
    (supported : Common protocol) :
    ApplicationMessage.proof_message_payload protocol payload = ok (commonPayload protocol payload) := by
  obtain ⟨sync, selected, transport, compact, format, baud⟩ := command_payload payload
  obtain ⟨error, alarm⟩ := diagnostic_payload first payload
  cases protocol <;> simp_all [Common, commonPayload, ApplicationMessage.proof_message_payload]

set_option linter.unusedSimpArgs false in
theorem no_verification (message : ApplicationMessage)
    (clear : message.transport_header.is_encrypted = ok false) :
    message.proof_requires_verification = ok false := by
  cases transport : message.transport_header <;>
    simp [transport, TransportHeader.is_encrypted, TransportHeader.short_header] at clear
  all_goals
    simp [transport, ApplicationMessage.proof_requires_verification, TransportHeader.short_header, clear]

theorem decode_payload_unencrypted (first : FirstLaw) (message : ApplicationMessage) (payload : Slice U8)
    (clear : message.transport_header.is_encrypted = ok false) (supported : Common message.protocol) :
    message.decode_payload payload = ok (commonPayload message.protocol payload) := by
  simp [ApplicationMessage.decode_payload, no_verification message clear, common_payload first _ _ supported]

theorem decode_unencrypted (first : FirstLaw) (message : ApplicationMessage)
    (clear : message.transport_header.is_encrypted = ok false) (supported : Common message.protocol) :
    message.decode = ok (commonPayload message.protocol message.payload) := by
  simp [ApplicationMessage.decode, clear,
    decode_payload_unencrypted first message message.payload clear supported]

def noHeader (protocol : ApplicationProtocol) (data : Slice U8) :
    core.result.Result ApplicationMessage ApplicationLayerError :=
  match data.val.head? with
  | none => .Err .InsufficientData
  | some ci =>
    let body := data.drop 1#usize
    match commonPayload protocol body with
    | .Err error => .Err error
    | .Ok _ => .Ok ⟨ci, protocol, .None, none, none, body⟩

theorem plus_zero : (1#usize + 0#usize : Result Usize) = ok 1#usize := by
  have checked := Usize.add_spec (x := 1#usize) (y := 0#usize) (by scalar_tac)
  generalize evaluated : (1#usize + 0#usize : Result Usize) = result
  rw [evaluated] at checked
  cases result using Result.cases <;> simp_all
  exact UScalar.eq_of_val_eq (by simpa using checked)

theorem parse_no_header (first : FirstLaw) (control : ControlInformation) (protocol : ApplicationProtocol)
    (data : Slice U8) (supported : Common protocol)
    (route : ApplicationMessage.proof_message_route control data = ok (.Ok (protocol, 0#usize))) :
    ApplicationMessage.parse control data = ok (noHeader protocol data) := by
  unfold ApplicationMessage.parse noHeader
  rcases wire : data.val with _ | ⟨ci, rest⟩
  · simp [route, wire, core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · have suffix := drop_one data (by simp [wire])
    simp [route, wire, core.slice.Slice.get, suffix, first, ApplicationMessage.proof_message_header,
      plus_zero, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
    simp [ApplicationMessage.proof_accept_message, TransportHeader.is_encrypted, TransportHeader.short_header,
      common_payload first _ _ supported]
    split <;> simp_all

#print axioms decode_unencrypted
#print axioms parse_no_header

end ProductionMessage
