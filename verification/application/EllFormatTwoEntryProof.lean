import ExtendedLinkProof
import ShortTransportHeaderProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.m_bus_core
open m_bus_application_layer.extended_link_layer

namespace EllFormatTwoEntry

def agrees (wire : List U8) : core.result.Result UserDataBlock ApplicationLayerError → Prop :=
  match ExtendedLinkProof.expected .FormatII wire with
  | .Err error => fun result => result = .Err error
  | .Ok (ell, _) => fun result =>
    ∃ (header : ShortTplHeader) (payload : Slice U8),
      header.control_information = 0x8D#u8 ∧ header.access_number = ell.access_number ∧
      header.status = ell.communication_control ∧ header.configuration_field.raw.val = 0 ∧
      payload.val = wire.drop 8 ∧
      result = .Ok (.VariableDataStructureWithShortTplHeader (some ell) none header payload)

private theorem control : ControlInformation.from 0x8D#u8 = ok (.Ok .ExtendedLinkLayerII) := rfl

private theorem consumed_size (wire : List U8) (ell : ExtendedLinkLayer) (consumed : Usize)
    (decoded : ExtendedLinkProof.expected .FormatII wire = .Ok (ell, consumed)) :
    consumed = 8#usize := by
  unfold ExtendedLinkProof.expected at decoded
  split at decoded <;> cases decoded <;> first | rfl | contradiction

theorem parse_mode (data : Slice U8) (strict : Bool) (tail : List U8)
    (wire : data.val = 0x8D#u8 :: tail) :
    UserDataBlock.parse data strict ⦃ agrees tail ⦄ := by
  let rest := data.drop 1#usize
  have restBytes : rest.val = tail := by simp [rest, wire]
  have parsed := ExtendedLinkProof.parse_exact rest .FormatII
  rw [restBytes] at parsed
  unfold UserDataBlock.parse
  simp [core.slice.Slice.is_empty, Slice.index_usize, wire, control,
    core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    ← show rest = data.drop 1#usize from rfl, parsed]
  cases decoded : ExtendedLinkProof.expected .FormatII tail with
  | Err error =>
    simp [agrees, decoded, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok pair =>
    obtain ⟨ell, consumed⟩ := pair
    have size := consumed_size tail ell consumed decoded
    subst consumed
    have bound : 8 ≤ tail.length := ExtendedLinkProof.consumed_expected_in_bounds _ _ _ decoded
    have noOverflow : (1#usize).val + (8#usize).val ≤ UScalar.max .Usize := by scalar_tac
    simp [decoded, parse_status_field, agrees]
    apply spec_bind (UScalar.add_spec (x := 1#usize) (y := 8#usize) noOverflow)
    intro offset offsetEq
    apply spec_bind (OmsShortTransport.status_preserved ell.communication_control)
    rintro _ rfl
    have zeroConfiguration : ConfigurationField.from_bytes 0#u8 0#u8 ⦃ field => field.raw.val = 0 ⦄ := by
      unfold ConfigurationField.from_bytes
      apply spec_bind (WireBytes.littleEndianWord 0#u8 0#u8)
      intro word zero
      exact (spec_ok _).2 (by simpa using zero)
    apply spec_bind zeroConfiguration
    intro field zero
    have fits : offset.val ≤ tail.length + 1 := by simp at offsetEq; omega
    have payload : (data.drop offset).val = tail.drop 8 := by simp [wire, offsetEq]
    simp [fits]
    exact ⟨zero, by simpa using payload⟩

theorem strict (data : Slice U8) (tail : List U8) (wire : data.val = 0x8D#u8 :: tail) :
    parse_application_layer_strict_afl data ⦃ agrees tail ⦄ :=
  parse_mode data true tail wire

theorem compatible (data : Slice U8) (tail : List U8) (wire : data.val = 0x8D#u8 :: tail) :
    UserDataBlock.Insts.CoreConvertTryFromSharedASliceU8ApplicationLayerError.try_from data
      ⦃ agrees tail ⦄ :=
  parse_mode data false tail wire

#print axioms strict
#print axioms compatible

end EllFormatTwoEntry
