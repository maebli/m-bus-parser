import FixedDataEntryProof
import ShortTransportHeaderProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.m_bus_core

namespace FixedDataEntry

inductive FixedError where
  | short
  | invalid (digits : Array U8 4#usize) (partialNumber : Nat)

structure FixedValue where
  identification : Nat
  access : U8
  status : U8
  deviceAndUnit : Nat
  firstCounter : Nat
  secondCounter : Nat

private def decimal (a b c d : U8) : Except FixedError Nat :=
  match MeterIdentification.decimalValue 0 [d, c, b, a] with
  | .ok n => .ok n
  | .error n => .error (.invalid (Array.make 4#usize [a, b, c, d]) n)

private theorem word_value (high low : U8) :
    (core.num.U16.from_be_bytes (Array.make 2#usize [high, low])).val =
      256 * high.val + low.val := by
  change (BitVec.fromBEBytes [high.bv, low.bv]).toNat = _
  have bytes (hi lo : BitVec 8) : BitVec.fromBEBytes [hi, lo] = hi ++ lo := by
    simp [BitVec.fromBEBytes]
    change lo.setWidth 16 ||| ((hi ||| (0#8 <<< 8)).setWidth 16 <<< 8) = hi ++ lo
    simpa [BitVec.or_comm] using (BitVec.setWidth_append_eq_shiftLeft_setWidth_or
      (w'' := 16) (b := hi) (b' := lo)).symm
  rw [bytes, BitVec.toNat_append_eq_mul_add]
  simp [Nat.mul_comm]

def expected (tail : List U8) : Except FixedError FixedValue := do
  let a :: b :: c :: d :: rest := tail | .error .short
  let identification ← decimal a b c d
  let access :: status :: high :: low :: e :: f :: g :: h :: rest := rest | .error .short
  let first ← decimal e f g h
  let i :: j :: k :: l :: _ := rest | .error .short
  let second ← decimal i j k l
  .ok ⟨identification, access, status, 256 * high.val + low.val, first, second⟩

def agrees : Except FixedError FixedValue → core.result.Result UserDataBlock ApplicationLayerError → Prop
  | .error .short, result => result = .Err .InsufficientData
  | .error (.invalid digits expected), .Err (.IdentificationNumberError original partialNumber) =>
    original = digits ∧ partialNumber.val = expected
  | .ok expected, .Ok (.FixedDataStructure identification access status deviceAndUnit first second) =>
    identification.number.val = expected.identification ∧ access = expected.access ∧
      status = expected.status ∧ deviceAndUnit.val = expected.deviceAndUnit ∧
      first.count.val = expected.firstCounter ∧ second.count.val = expected.secondCounter
  | _, _ => False

private theorem parsed_id (digits : Array U8 4#usize) :
    IdentificationNumber.from_bcd_hex_digits digits ⦃ result =>
      MeterIdentification.hasValue digits (MeterIdentification.decimalValue 0 digits.val.reverse)
        (match result with | .Ok id => .Ok id.number | .Err error => .Err error) ⦄ := by
  unfold IdentificationNumber.from_bcd_hex_digits
  apply spec_bind (MeterIdentification.identification_correct digits)
  intro result checked
  cases result <;> simpa [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, spec_ok]
    using checked

private theorem parsed_counter (digits : Array U8 4#usize) :
    Counter.from_bcd_hex_digits digits ⦃ result =>
      MeterIdentification.hasValue digits (MeterIdentification.decimalValue 0 digits.val.reverse)
        (match result with | .Ok counter => .Ok counter.count | .Err error => .Err error) ⦄ := by
  unfold Counter.from_bcd_hex_digits
  apply spec_bind (MeterIdentification.identification_correct digits)
  intro result checked
  cases result <;> simpa [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, spec_ok]
    using checked

private theorem read_empty (model : IteratorContract) (iter : SkipBytes)
    (remaining : model.remaining iter []) {α : Type} {post : α → Prop}
    {k : Option U8 × SkipBytes → Result α}
    (afterRead : ∀ final, k (none, final) ⦃ post ⦄) :
    (nextByte iter >>= k) ⦃ post ⦄ := by
  apply spec_bind (model.next iter [] remaining)
  rintro ⟨_, final⟩ ⟨rfl, _⟩
  exact afterRead final

private theorem read_cons (model : IteratorContract) (iter : SkipBytes)
    (byte : U8) (tail : List U8) (remaining : model.remaining iter (byte :: tail))
    {α : Type} {post : α → Prop} {k : Option U8 × SkipBytes → Result α}
    (afterRead : ∀ final, model.remaining final tail → k (some byte, final) ⦃ post ⦄) :
    (nextByte iter >>= k) ⦃ post ⦄ := by
  apply spec_bind (model.next iter (byte :: tail) remaining)
  rintro ⟨_, final⟩ ⟨rfl, rest⟩
  exact afterRead final rest

set_option maxHeartbeats 6000000 in
theorem complete (model : IteratorContract) (data : Slice U8) (strict : Bool) (ci : U8)
    (tail : List U8) (legacy : ci = 0x73#u8 ∨ ci = 0x77#u8) (wire : data.val = ci :: tail) :
    UserDataBlock.parse data strict ⦃ agrees (expected tail) ⦄ := by
  have nonAfl : ci ≠ 0x90#u8 := by rcases legacy with rfl | rfl <;> decide
  have control : ControlInformation.from ci = ok (.Ok .ResponseWithFixedDataStructure) := by
    rcases legacy with rfl | rfl <;> rfl
  unfold UserDataBlock.parse expected
  simp [core.slice.Slice.is_empty, Slice.index_usize, wire, control, nonAfl,
    core.slice.Slice.iter, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (model.start data)
  intro iter rep
  simp [wire] at rep
  rcases tail with _ | ⟨a, tail⟩
  · apply read_empty model iter rep
    intro _
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp [agrees, Bind.bind, spec_ok]
  apply read_cons model iter a tail rep
  intro iter rep
  simp
  rcases tail with _ | ⟨b, tail⟩
  · apply read_empty model iter rep
    intro _
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp [agrees, Bind.bind, spec_ok]
  apply read_cons model iter b tail rep
  intro iter rep
  simp
  rcases tail with _ | ⟨c, tail⟩
  · apply read_empty model iter rep
    intro _
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp [agrees, Bind.bind, spec_ok]
  apply read_cons model iter c tail rep
  intro iter rep
  simp
  rcases tail with _ | ⟨d, tail⟩
  · apply read_empty model iter rep
    intro _
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp [agrees, Bind.bind, spec_ok]
  apply read_cons model iter d tail rep
  intro iter rep
  simp
  have identification := parsed_id (Array.make 4#usize [a, b, c, d])
  apply spec_bind identification
  intro decoded checked
  cases decoded
  case Err error =>
    cases error <;> simp only [MeterIdentification.hasValue] at checked
    next original partialNumber =>
      obtain ⟨rfl, rejected⟩ := checked
      change MeterIdentification.decimalValue 0 [d, c, b, a] = _ at rejected
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, decimal, rejected, agrees, Bind.bind, Except.bind, spec_ok]
  case' Ok id =>
    simp [MeterIdentification.hasValue, Array.make] at checked
    simp [decimal, checked]
  rcases tail with _ | ⟨access, tail⟩
  · apply read_empty model iter rep
    intro _
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp [agrees, Bind.bind, Except.bind, spec_ok]
  apply read_cons model iter access tail rep
  intro iter rep
  simp
  rcases tail with _ | ⟨status, tail⟩
  · apply read_empty model iter rep
    intro _
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp [agrees, Bind.bind, Except.bind, spec_ok]
  apply read_cons model iter status tail rep
  intro iter rep
  simp
  unfold parse_status_field
  apply spec_bind (OmsShortTransport.status_preserved status)
  intro decodedStatus exactStatus
  subst decodedStatus
  rcases tail with _ | ⟨high, tail⟩
  · apply read_empty model iter rep
    intro _
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp [agrees, Bind.bind, Except.bind, spec_ok]
  apply read_cons model iter high tail rep
  intro iter rep
  simp
  rcases tail with _ | ⟨low, tail⟩
  · apply read_empty model iter rep
    intro _
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp [agrees, Bind.bind, Except.bind, spec_ok]
  apply read_cons model iter low tail rep
  intro iter rep
  simp
  simp [lift]
  rcases tail with _ | ⟨e, tail⟩
  · apply read_empty model iter rep
    intro _
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp [agrees, Bind.bind, Except.bind, spec_ok]
  apply read_cons model iter e tail rep
  intro iter rep
  simp
  rcases tail with _ | ⟨f, tail⟩
  · apply read_empty model iter rep
    intro _
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp [agrees, Bind.bind, Except.bind, spec_ok]
  apply read_cons model iter f tail rep
  intro iter rep
  simp
  rcases tail with _ | ⟨g, tail⟩
  · apply read_empty model iter rep
    intro _
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp [agrees, Bind.bind, Except.bind, spec_ok]
  apply read_cons model iter g tail rep
  intro iter rep
  simp
  rcases tail with _ | ⟨h, tail⟩
  · apply read_empty model iter rep
    intro _
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp [agrees, Bind.bind, Except.bind, spec_ok]
  apply read_cons model iter h tail rep
  intro iter rep
  simp
  have first := parsed_counter (Array.make 4#usize [e, f, g, h])
  apply spec_bind first
  intro decoded checked
  cases decoded
  case Err error =>
    cases error <;> simp only [MeterIdentification.hasValue] at checked
    next original partialNumber =>
      obtain ⟨rfl, rejected⟩ := checked
      change MeterIdentification.decimalValue 0 [h, g, f, e] = _ at rejected
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, rejected, agrees, Bind.bind, Except.bind, spec_ok]
  case' Ok firstCounter =>
    simp [MeterIdentification.hasValue, Array.make] at checked
    simp [checked]
  rcases tail with _ | ⟨i, tail⟩
  · apply read_empty model iter rep
    intro _
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp [agrees, Bind.bind, Except.bind, spec_ok]
  apply read_cons model iter i tail rep
  intro iter rep
  simp
  rcases tail with _ | ⟨j, tail⟩
  · apply read_empty model iter rep
    intro _
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp [agrees, Bind.bind, Except.bind, spec_ok]
  apply read_cons model iter j tail rep
  intro iter rep
  simp
  rcases tail with _ | ⟨k, tail⟩
  · apply read_empty model iter rep
    intro _
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp [agrees, Bind.bind, Except.bind, spec_ok]
  apply read_cons model iter k tail rep
  intro iter rep
  simp
  rcases tail with _ | ⟨l, tail⟩
  · apply read_empty model iter rep
    intro _
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp [agrees, Bind.bind, Except.bind, spec_ok]
  apply read_cons model iter l tail rep
  intro iter rep
  simp
  have second := parsed_counter (Array.make 4#usize [i, j, k, l])
  apply spec_bind second
  intro decoded checked
  cases decoded
  case Err error =>
    cases error <;> simp only [MeterIdentification.hasValue] at checked
    next original partialNumber =>
      obtain ⟨rfl, rejected⟩ := checked
      change MeterIdentification.decimalValue 0 [l, k, j, i] = _ at rejected
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, rejected, agrees, Bind.bind, Except.bind, spec_ok]
  case' Ok secondCounter =>
    simp [MeterIdentification.hasValue, Array.make] at checked
    simp [checked]
  simp [agrees, Bind.bind, Except.bind, word_value]

theorem expected_take (tail : List U8) : expected (tail.take 16) = expected tail := by
  repeat' first | rfl | rcases tail with _ | ⟨_, tail⟩

#print axioms complete

end FixedDataEntry
