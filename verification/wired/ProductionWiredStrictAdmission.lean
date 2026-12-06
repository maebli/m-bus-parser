import ProductionStrictAdmission
import ProductionWiredStrictCompatibilityProof

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data wired_mbus_link_layer m_bus_application_layer
open ProductionWiredRoot

namespace ProductionWiredStrictAdmission

theorem accepted (wire : Slice U8) (packet : Packet) (success : strict wire = ok (.Ok packet)) :
    legacy wire = ok (.Ok packet) := by
  rw [strict_exact] at success
  rw [legacy_exact]
  unfold outcome at *
  cases linked : link wire with
  | div => simp [linked] at success
  | vis e k =>
    have checked := ProductionWired.parse_correct ProductionWiredStd.slice_fold wire rfl rfl
    change link wire ⦃ _ ⦄ at checked
    simp [linked] at checked
  | ret result =>
    rw [linked, bind_ok] at success
    rw [bind_ok]
    cases result with
    | Err error => simp at success
    | Ok frame =>
      unfold assemble at *
      cases choice : payload frame with
      | none => simpa [choice, require] using success
      | some body =>
        have st := ProductionApplicationEntry.strict_afl_exact body (ProductionPublicDispatch.first_byte body)
          (ProductionPublicDispatch.authentication_marker body)
        have co := ProductionApplicationEntry.compatible_exact body (ProductionPublicDispatch.first_byte body)
          (ProductionPublicDispatch.authentication_marker body)
        rw [← ProductionPublicDispatch.exact] at st co
        obtain ⟨strictResult, ran⟩ := ProductionWiredEnvelopeReturn.all_application_inputs
          (ProductionWiredMessageReturn.leaf_returns ProductionMessageClosure.message_returns) body true
        cases strictResult with
        | Err error => simp [choice, parserFor, st, ran, require] at success
        | Ok value =>
          have same := ProductionStrictAdmission.accepted_on_every_body body value ran
          simpa [choice, parserFor, co, same, st, ran, require] using success

#print axioms accepted

end ProductionWiredStrictAdmission
