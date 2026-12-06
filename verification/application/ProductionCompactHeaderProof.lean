import ProductionCompactHeaderLowered
import WireBytes

open Aeneas Aeneas.Std Result WP m_bus_application_layer

namespace ProductionCompactHeaderProof

def agrees (wire : List U8) :
    core.result.Result compact.CompactFrame m_bus_application_layer.m_bus_core.ApplicationLayerError → Prop :=
  match wire with
  | sigLow :: sigHigh :: crcLow :: crcHigh :: payload => fun result =>
    match result with
    | .Ok frame => frame.signature.val = sigLow.val + 256 * sigHigh.val ∧
        frame.full_frame_crc.val = crcLow.val + 256 * crcHigh.val ∧ frame.data.val = payload
    | .Err _ => False
  | _ => fun result => result = .Err .InsufficientData

theorem parse_correct (data : Slice U8) : compact.CompactFrame.parse data ⦃ agrees data.val ⦄ := by
  unfold compact.CompactFrame.parse
  rcases wire : data.val with _ | ⟨sigLow, _ | ⟨sigHigh, _ | ⟨crcLow, _ | ⟨crcHigh, payload⟩⟩⟩⟩
  all_goals simp [Slice.index_usize, wire, agrees]
  simp only [Usize.sub]
  step
  step; (simp [wire] at *; omega)
  step; try (simp [Slice.length, wire] at *; omega)
  apply spec_bind (WireBytes.littleEndianWord sigLow sigHigh)
  intro sig sigValue
  apply spec_bind (WireBytes.littleEndianWord crcLow crcHigh)
  intro crc crcValue
  simp [spec_ok, wire, sigValue, crcValue, rest_post]
  simp [wire] at i1_post
  omega
#print axioms parse_correct

end ProductionCompactHeaderProof
