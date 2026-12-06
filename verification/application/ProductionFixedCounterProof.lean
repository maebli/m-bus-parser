import ProductionFixedResponseProof
open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.m_bus_core

namespace ProductionFixedResponse

def ordered (ci a b c d : U8) : Array U8 4#usize :=
  if ci = 0x77#u8 then group d c b a else group a b c d

theorem wire_order (ci a b c d : U8) :
    order ci (group a b c d) = ok (ordered ci a b c d) := by
  by_cases reverse : ci = 0x77#u8 <;>
    simp [order, UserDataBlock.proof_dispatch_fixed.closure.Insts.CoreOpsFunctionFnTupleArrayU84ArrayU84.call,
      ordered, group, reverse, Array.to_slice_mut, Array.to_slice, Array.from_slice, core.slice.Slice.reverse,
      Array.make, lift]

private theorem decimal_bound (bytes : List U8) (acc value : Nat)
    (valid : MeterIdentification.decimalValue acc bytes = .ok value) :
    value < (acc + 1) * 100 ^ bytes.length := by
  induction bytes generalizing acc with
  | nil => simp [MeterIdentification.decimalValue] at valid; simp [← valid]
  | cons x xs ih =>
    simp only [MeterIdentification.decimalValue] at valid
    split at valid
    · rename_i small
      have bound := ih _ valid
      have limit : 100 * acc + 10 * (x.val / 16) + x.val % 16 + 1 ≤ (acc + 1) * 100 := by omega
      exact lt_of_lt_of_le bound (by simpa [Nat.pow_succ', Nat.mul_assoc] using Nat.mul_le_mul_right (100 ^ xs.length) limit)
    · contradiction

def counterResult (digits : Array U8 4#usize) (status : U8) (out : core.result.Result Counter ApplicationLayerError) : Prop :=
  if status &&& 1#u8 = 1#u8 then
    ∃ c, out = .Ok c ∧ c.count = core.num.I32.from_le_bytes digits
  else
    match MeterIdentification.decimalValue 0 digits.val.reverse with
    | .ok value => ∃ c, out = .Ok c ∧ c.count.val = (value : Int)
    | .error value => ∃ partialId : U32, out = .Err (.IdentificationNumberError digits partialId) ∧ partialId.val = value

theorem counter_value (ci status a b c d : U8) :
    counter (ci,status) (group a b c d) ⦃ counterResult (ordered ci a b c d) status ⦄ := by
  let digits := ordered ci a b c d
  simp only [counter, UserDataBlock.proof_dispatch_fixed.closure_1.Insts.CoreOpsFunctionFnTupleArrayU84ResultCounterApplicationLayerError.call,
    wire_order, bind_ok, StatusField.COUNTER_BINARY_SIGNED,
    _root_.m_bus_application_layer._.StatusField.from_bits_retain,
    _root_.m_bus_application_layer._.InternalBitFlags.from_bits_retain,
    _root_.m_bus_application_layer._.StatusField.contains, _root_.m_bus_application_layer._.InternalBitFlags.contains,
    lift]
  by_cases binary : status &&& 1#u8 = 1#u8
  · simp [binary, counterResult, spec_ok]
  · simp [binary, Counter.from_bcd_hex_digits]
    apply spec_bind (MeterIdentification.identification_correct digits)
    intro outcome agrees
    cases outcome with
    | Ok value =>
      change MeterIdentification.decimalValue 0 digits.val.reverse = .ok value.val at agrees
      have bound := decimal_bound _ _ _ agrees
      have length : digits.val.length = 4 := digits.property
      simp [length] at bound
      have cast := UScalar.hcast_inBounds_spec .I32 value (by scalar_tac)
      simp [lift] at cast
      simp [core.result.Result.Insts.CoreOpsTry.branch, counterResult, binary, ← show digits = ordered ci a b c d from rfl, agrees, lift, cast, spec_ok]
    | Err error =>
      cases error <;> simp [MeterIdentification.hasValue] at agrees
      rename_i reported accumulator
      obtain ⟨rfl, exactValue⟩ := agrees
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        counterResult, binary, ← show digits = ordered ci a b c d from rfl, exactValue, spec_ok]

#print axioms counter_value
end ProductionFixedResponse
