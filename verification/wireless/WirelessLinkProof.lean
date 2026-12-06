import WirelessPayloadProof
import WirelessManufacturerProof
import FunctionProof

open Aeneas Aeneas.Std Result WP wireless_mbus_link_layer wireless_mbus_link_layer.m_bus_core

namespace WirelessLink

def functionValue : core.result.Result Function m_bus_core.FrameError → Option Function
  | .Ok value => some value
  | .Err _ => none

def agrees (wire : List U8) : core.result.Result WirelessFrame wireless_mbus_link_layer.FrameError → Prop
  | outcome =>
    if wire.length = 0 then outcome = .Err .EmptyData
    else if wire.length = 1 then outcome = .Err .TooShort
    else
      match outcome with
      | .Ok frame =>
        WirelessAddress.agrees (wire.drop 2) (.Ok frame.manufacturer_id) ∧
          wire[0]!.val + 1 = wire.length ∧ frame.control_field = wire[1]! ∧
          frame.function = functionValue (WiredFrames.supportedFunction wire[1]!) ∧
          frame.data.val = (wire.drop 10).take (OmsFormatA.payloadEnd wire - 10)
      | .Err (.WrongLength expected actual) =>
        (∃ id, WirelessAddress.agrees (wire.drop 2) (.Ok id)) ∧
          wire[0]!.val + 1 ≠ wire.length ∧
          expected.val = wire[0]!.val + 1 ∧ actual.val = wire.length
      | .Err error => WirelessAddress.agrees (wire.drop 2) (.Err error)

theorem wireless_link_correct (data : Slice U8) :
    WirelessFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from data
      ⦃ agrees data.val ⦄ := by
  unfold WirelessFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from
  dsimp only
  split
  · have empty : data.val.length = 0 := by scalar_tac
    simp [spec_ok, agrees, empty]
  · have singleton : data.val.length = 1 := by scalar_tac
    simp [spec_ok, agrees, singleton]
  · have hasHeader : 2 ≤ data.val.length := by scalar_tac
    step
    step
    step
    have lengthByte : length_byte = data.val[0]! := by
      rw [getElem!_pos data.val 0 (by omega), ← length_byte_post]
    have controlByte : control_field = data.val[1]! := by
      rw [getElem!_pos data.val 1 (by omega), ← control_field_post]
    have rest : s.val = data.val.drop 2 := by simpa using s_post
    have nonempty : data.val.length ≠ 0 := by omega
    have nonsingleton : data.val.length ≠ 1 := by omega
    apply spec_bind (WirelessAddress.manufacturer_id_correct s)
    intro manufacturer checked
    cases manufacturer with
    | Err error =>
      cases error <;> simp_all [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, agrees, spec_ok,
        WirelessAddress.agrees]
    | Ok id =>
      have restLong : 9 ≤ s.val.length := checked.1
      have payloadFits : 10 ≤ data.val.length := by rw [rest, List.length_drop] at restLong; omega
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [WiredFrames.function_decoded]
      simp only [bind_ok]
      let decoded := WiredFrames.supportedFunction control_field
      have optional : (match decoded with
        | .Ok value => ok (some value)
        | .Err _ => ok none) ⦃ value => value = functionValue decoded ⦄ := by
        cases decoded <;> simp [functionValue, spec_ok]
      apply spec_bind optional
      intro function functionMatches
      apply spec_mono (OmsFormatA.wireless_payload_correct data length_byte control_field function id payloadFits)
      intro output matchesPayload
      cases output with
      | Ok frame =>
        obtain ⟨equalLength, rawControl, decodedFunction, frameId, payload⟩ := matchesPayload
        simp only [agrees, nonempty, nonsingleton, ↓reduceIte]
        exact ⟨by simpa [rest, frameId] using checked, by simpa [lengthByte] using equalLength,
          rawControl.trans controlByte, by simpa [decoded, controlByte] using decodedFunction.trans functionMatches, payload⟩
      | Err error =>
        cases error <;> try contradiction
        rename_i expected actual
        obtain ⟨differentLength, expectedLength, actualLength⟩ := matchesPayload
        simp only [agrees, nonempty, nonsingleton, ↓reduceIte]
        exact ⟨⟨id, by simpa [rest] using checked⟩, by simpa [lengthByte] using differentLength,
          by simpa [lengthByte] using expectedLength, actualLength⟩

#print axioms wireless_link_correct

private theorem same_frame (wire : List U8) (left right : WirelessFrame)
    (nonempty : wire.length ≠ 0) (nonsingleton : wire.length ≠ 1)
    (leftAgrees : agrees wire (.Ok left)) (rightAgrees : agrees wire (.Ok right)) : left = right := by
  simp only [agrees, nonempty, nonsingleton, ↓reduceIte] at leftAgrees rightAgrees
  obtain ⟨leftAddress, _, leftControl, leftFunction, leftBytes⟩ := leftAgrees
  obtain ⟨rightAddress, _, rightControl, rightFunction, rightBytes⟩ := rightAgrees
  have sameControl := leftControl.trans rightControl.symm
  have sameFunction := leftFunction.trans rightFunction.symm
  have sameAddress : left.manufacturer_id = right.manufacturer_id := by
    have same := WirelessAddress.agrees_unique (wire.drop 2) _ _ leftAddress rightAddress
    exact core.result.Result.Ok.inj same
  have sameBytes := (Slice.eq_iff _ _).2 (leftBytes.trans rightBytes.symm)
  cases left
  cases right
  simp_all

theorem agrees_unique (wire : List U8) (left right : core.result.Result WirelessFrame wireless_mbus_link_layer.FrameError)
    (leftAgrees : agrees wire left) (rightAgrees : agrees wire right) : left = right := by
  by_cases empty : wire.length = 0
  · simp only [agrees, empty, ↓reduceIte] at leftAgrees rightAgrees
    exact leftAgrees.trans rightAgrees.symm
  by_cases singleton : wire.length = 1
  · simp only [agrees, singleton, ↓reduceIte] at leftAgrees rightAgrees
    exact leftAgrees.trans rightAgrees.symm
  cases left with
  | Ok left =>
    cases right with
    | Ok right => exact congrArg core.result.Result.Ok (same_frame wire _ _ empty singleton leftAgrees rightAgrees)
    | Err error =>
      cases error <;> simp only [agrees, empty, singleton, ↓reduceIte] at leftAgrees rightAgrees
      all_goals grind [WirelessAddress.agrees_unique]
  | Err error =>
    cases right with
    | Ok right =>
      cases error <;> simp only [agrees, empty, singleton, ↓reduceIte] at leftAgrees rightAgrees
      all_goals grind [WirelessAddress.agrees_unique]
    | Err other =>
      cases error <;> cases other <;> simp only [agrees, empty, singleton, ↓reduceIte] at leftAgrees rightAgrees
      all_goals grind [WirelessAddress.agrees_unique, UScalar.eq_of_val_eq]

theorem wireless_link_exact (data : Slice U8)
    (outcome : core.result.Result WirelessFrame wireless_mbus_link_layer.FrameError) :
    WirelessFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from data = ok outcome ↔
      agrees data.val outcome := by
  constructor
  · intro returned
    have checked := wireless_link_correct data
    rw [returned, spec_ok] at checked
    exact checked
  · intro expected
    have checked := wireless_link_correct data
    cases returned : WirelessFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from data with
    | ret actual =>
      rw [returned, spec_ok] at checked
      exact congrArg ok (agrees_unique data.val actual outcome checked expected)
    | vis effect continuation => simp [returned] at checked
    | div => simp [returned] at checked

#print axioms agrees_unique
#print axioms wireless_link_exact

end WirelessLink
