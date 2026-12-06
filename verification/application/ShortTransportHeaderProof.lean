import ShortTransportStatusProof
import WireBytes

open Aeneas Aeneas.Std Result WP m_bus_application_layer

namespace OmsShortTransport

def agrees (ci : U8) (wire : List U8) :
    core.result.Result ShortTplHeader m_bus_application_layer.m_bus_core.ApplicationLayerError → Prop :=
  match wire with
  | access :: status :: low :: high :: _ => fun result =>
    match result with
    | .Ok header => header.control_information = ci ∧ header.access_number = access ∧
        header.status = status ∧ header.configuration_field.raw.val = low.val + 256 * high.val
    | .Err _ => False
  | _ => fun result => result = .Err .InsufficientData

theorem parse_correct (input : Slice U8) (ci : U8) :
    ShortTplHeader.parse input ci ⦃ agrees ci input.val ⦄ := by
  unfold ShortTplHeader.parse
  rcases bytes : input.val with _ | ⟨access, _ | ⟨status, _ | ⟨low, _ | ⟨high, payload⟩⟩⟩⟩
  all_goals simp [Slice.index_usize, bytes, agrees]
  apply spec_bind (status_preserved status)
  rintro _ rfl
  simp [m_bus_application_layer.m_bus_core.ConfigurationField.from_bytes]
  apply spec_bind (WireBytes.littleEndianWord low high)
  intro word value
  simpa [spec_ok] using value

#print axioms parse_correct

end OmsShortTransport
