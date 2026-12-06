import Aeneas

open Aeneas Aeneas.Std Result WP

namespace CrcPolynomial

def polynomialBit (state : BitVec 16) : BitVec 16 :=
  if state.msb then (state <<< 1) ^^^ 0x3D65 else state <<< 1

def polynomialByte (state : BitVec 16) : BitVec 16 :=
  polynomialBit^[8] state

open core.iter.range
theorem signedRange (range : core.ops.range.Range I32) :
    IteratorRange.next StepI32 range ⦃ (which : Option I32) (next : core.ops.range.Range I32) =>
      (if range.start.val < range.end.val then which = some range.start ∧ next.start.val = range.start.val + 1
       else which = none ∧ next = range) ∧ next.end = range.end ⦄ := by
  simp [IteratorRange.next, IScalarStep, IScalarStep.forward_checked]
  change (if decide (range.start.val < range.end.val) = true then _ else _) ⦃ _ ⦄
  by_cases advances : range.start.val < range.end.val
  · have fits : range.start.val + 1 ≤ I32.max := by scalar_tac
    simp [advances, fits, spec_ok]
  · simp [advances, spec_ok]

end CrcPolynomial
