import TrailingCrcProof

open Aeneas Aeneas.Std Result WP wireless_mbus_link_layer

namespace OmsFormatA

def payloadEnd (wire : List U8) : Nat :=
  (trailingCrcOffset wire).getD wire.length

def payloadAgrees (data : Slice U8) (lengthByte control : U8)
    (function : Option m_bus_core.Function) (manufacturer : ManufacturerId) :
    core.result.Result WirelessFrame FrameError → Prop
  | .Ok frame =>
    lengthByte.val + 1 = data.val.length ∧
      frame.control_field = control ∧ frame.function = function ∧
      frame.manufacturer_id = manufacturer ∧
      frame.data.val = (data.val.drop 10).take (payloadEnd data.val - 10)
  | .Err (.WrongLength expected actual) =>
    lengthByte.val + 1 ≠ data.val.length ∧
      expected.val = lengthByte.val + 1 ∧ actual.val = data.val.length
  | .Err _ => False

private theorem payloadEnd_bounds (wire : List U8) (enough : 10 ≤ wire.length) :
    10 ≤ payloadEnd wire ∧ payloadEnd wire ≤ wire.length := by
  unfold payloadEnd trailingCrcOffset
  by_cases long : 12 ≤ wire.length
  · cases blockValid wire <;> simp [long] <;> omega
  · simp [long, enough]

theorem wireless_payload_correct (data : Slice U8) (lengthByte control : U8)
    (function : Option m_bus_core.Function) (manufacturer : ManufacturerId)
    (enough : 10 ≤ data.val.length) :
    WirelessFrame.from_manufacturer data lengthByte control function manufacturer
      ⦃ payloadAgrees data lengthByte control function manufacturer ⦄ := by
  unfold WirelessFrame.from_manufacturer
  simp [lift]
  step
  have expectedSize : expected.val = lengthByte.val + 1 := by simpa using expected_post
  by_cases sameSize : lengthByte.val + 1 = data.val.length
  · simp [expectedSize, sameSize]
    apply spec_bind (trailing_frame_crc_start_correct data)
    intro offset checked
    have endVal : (core.option.Option.unwrap_or offset data.len).val = payloadEnd data.val := by
      unfold payloadEnd
      rw [← checked]
      cases offset <;> rfl
    have bounds := payloadEnd_bounds data.val enough
    step
    simp [payloadAgrees, sameSize, s_post, List.slice, endVal]
  · simp [expectedSize, sameSize, spec_ok, payloadAgrees]

#print axioms wireless_payload_correct

end OmsFormatA
