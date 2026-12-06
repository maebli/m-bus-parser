import ValueExtensions
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP
open m_bus_application_layer.data_information m_bus_application_layer.value_information

namespace ValueExtensions

theorem highBit (byte : U8) :
    ((byte &&& 128#u8) = 0#u8) ↔ byte.val < 128 := by
  obtain ⟨⟨n⟩⟩ := byte
  change Fin 256 at n
  fin_cases n <;> decide

def extensionLength (count : Nat) (bytes : List U8) : Except DataInformationError Nat :=
  let continued := (bytes.takeWhile (fun byte => decide (128 ≤ byte.val))).length
  if 10 ≤ count + continued then
    if 10 < count + bytes.length then .error DataInformationError.InvalidValueInformation
    else .error DataInformationError.DataTooShort
  else if continued = bytes.length then .error DataInformationError.DataTooShort
  else .ok (count + continued + 1)

def agrees (data : List U8) (expected : Except DataInformationError Nat) :
    core.result.Result ValueInformationFieldExtensions DataInformationError → Prop
  | .Ok extension => ∃ size, expected = .ok size ∧ extension.val = data.take size
  | .Err error => expected = .error error

private theorem loop_correct (remaining : List U8) (data : Slice U8) (count : Usize)
    (rest : data.val.drop count.val = remaining) (bound : count.val ≤ 10) :
    ValueInformationFieldExtensions.new_loop data count
      ⦃ agrees data.val (extensionLength count.val remaining) ⦄ := by
  induction remaining generalizing count with
  | nil =>
    have exhausted : data.val.length ≤ count.val := List.drop_eq_nil_iff.mp rest
    unfold ValueInformationFieldExtensions.new_loop
    rw [loop.eq_1]
    simp [ValueInformationFieldExtensions.new_loop.body, Slice.len, Nat.not_lt_of_ge exhausted,
      agrees, extensionLength, Nat.not_lt_of_ge bound, spec_ok]
  | cons byte tail ih =>
    have within : count.val < data.val.length := by
      by_contra! past
      simp [List.drop_eq_nil_of_le past] at rest
    rw [List.drop_eq_getElem_cons within] at rest
    obtain ⟨headEq, tailEq⟩ := List.cons.inj rest
    unfold ValueInformationFieldExtensions.new_loop
    rw [loop.eq_1]
    simp [ValueInformationFieldExtensions.new_loop.body, Slice.len, within, Slice.index_usize, lift]
    by_cases limit : count = MAX_VIFE_RECORDS
    · simp [limit, agrees, extensionLength, MAX_VIFE_RECORDS, spec_ok]
    · have below : count.val < 10 := by
        have ne : count.val ≠ 10 :=
          fun h => limit (UScalar.eq_of_val_eq (by simpa [MAX_VIFE_RECORDS] using h))
        omega
      simp only [limit, ite_false]
      step
      have currentByte : data[count.val] = byte := headEq
      erw [currentByte]
      simp only [highBit]
      by_cases last : byte.val < 128
      · simp [last]
        have fits : r.val ≤ data.val.length := by omega
        step
        simp [agrees, extensionLength, Nat.not_le_of_gt last, Nat.not_le_of_gt below,
          x_post, r_post, List.slice]
      · have more : 128 ≤ byte.val := Nat.le_of_not_gt last
        have expected : extensionLength count.val (byte :: tail) = extensionLength r.val tail := by
          simp [extensionLength, more, r_post, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        simp [last, expected]
        have result := ih r (by simpa [r_post] using tailEq) (by omega)
        simpa [ValueInformationFieldExtensions.new_loop, ValueInformationFieldExtensions.new_loop.body,
          Slice.len, Slice.index_usize, lift, highBit] using result

theorem new_correct (data : Slice U8) :
    ValueInformationFieldExtensions.new data ⦃ agrees data.val (extensionLength 0 data.val) ⦄ := by
  simpa [ValueInformationFieldExtensions.new] using
    loop_correct data.val data 0#usize (by simp) (by decide)

theorem new_success_bounds (data : Slice U8) :
    ValueInformationFieldExtensions.new data
      ⦃ fun result => match result with
        | .Ok extension =>
          0 < extension.val.length ∧ extension.val.length ≤ 10 ∧
            extension.val.length ≤ data.val.length
        | .Err _ => True ⦄ := by
  apply spec_mono (new_correct data)
  intro result agreement
  cases result with
  | Err => trivial
  | Ok extension =>
    obtain ⟨size, expected, bytes⟩ := agreement
    let continued := (data.val.takeWhile (fun byte => decide (128 ≤ byte.val))).length
    have continuedFits : continued ≤ data.val.length :=
      (List.takeWhile_sublist (l := data.val) (fun byte : U8 => decide (128 ≤ byte.val))).length_le
    simp only [extensionLength, Nat.zero_add] at expected
    change (if 10 ≤ continued then
      if 10 < data.val.length then .error DataInformationError.InvalidValueInformation
      else .error DataInformationError.DataTooShort
      else if continued = data.val.length then .error DataInformationError.DataTooShort
      else .ok (continued + 1)) = Except.ok size at expected
    by_cases limit : 10 ≤ continued
    · by_cases over : 10 < data.val.length <;> simp [limit, over] at expected
    · by_cases exhausted : continued = data.val.length
      · have short : ¬10 ≤ data.val.length := exhausted ▸ limit
        simp [exhausted, short] at expected
      · simp [limit, exhausted] at expected
        simp only [bytes, List.length_take]
        omega

#print axioms new_correct
#print axioms new_success_bounds

end ValueExtensions
