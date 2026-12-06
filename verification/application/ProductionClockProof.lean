import ProductionClockCoreProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer application_message m_bus_core data_information

namespace ProductionClock

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.option.Option.ok_or core.convert.FromSame.from

theorem public_sitp_clock (payload : Slice U8) :
    parse_sitp_clock payload = expected .ClockSet payload false :=
  parse_exact .ClockSet payload false

noncomputable def messageExpected (protocol : ApplicationProtocol) (wire : Slice U8) :
    Result (Parsed ApplicationPayload) := do
  let payload := stripOptional wire
  if payload.val.length = 14 then
    let decoded ← expected protocol payload false
    match decoded with
    | .Err error => ok (.Err error)
    | .Ok (tag, value) => ok (.Ok (.Clock tag value))
  else ok (.Err (.InvalidDataLength 14#usize payload.len))

theorem selected_message (protocol : ApplicationProtocol) (payload : Slice U8)
    (clock : protocol = .ClockSet ∨ protocol = .ClockAdjust) :
    ApplicationMessage.proof_message_payload protocol payload = messageExpected protocol payload := by
  rcases clock with rfl | rfl
  all_goals
    simp [ApplicationMessage.proof_message_payload, messageExpected, strip_exact,
      require_length, UScalar.eq_equiv, parse_exact]
    split
    · simp
      congr 1
      funext decoded
      cases decoded with
      | Err error => simp
      | Ok fields => cases fields; simp
    · simp

set_option linter.unusedSimpArgs false in
theorem public_message_payload (message : ApplicationMessage) (payload : Slice U8)
    (unencrypted : message.transport_header.is_encrypted = ok false)
    (clock : message.protocol = .ClockSet ∨ message.protocol = .ClockAdjust) :
    message.decode_payload payload = messageExpected message.protocol payload := by
  have verify : message.proof_requires_verification = ok false := by
    cases transport : message.transport_header <;>
      simp [TransportHeader.is_encrypted, TransportHeader.short_header, transport] at unencrypted
    all_goals
      simp [TransportHeader.short_header, ApplicationMessage.proof_requires_verification, transport, unencrypted]
  simp [ApplicationMessage.decode_payload, verify,
    selected_message _ _ clock]

theorem public_message (message : ApplicationMessage)
    (unencrypted : message.transport_header.is_encrypted = ok false)
    (clock : message.protocol = .ClockSet ∨ message.protocol = .ClockAdjust) :
    message.decode = messageExpected message.protocol message.payload := by
  simp [ApplicationMessage.decode, unencrypted,
    public_message_payload message message.payload unencrypted clock]

#print axioms public_message_payload
#print axioms public_message
#print axioms public_sitp_clock
#print axioms shape_exact

end ProductionClock
