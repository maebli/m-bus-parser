import RecordMetadataIterator
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.value_information

namespace ProductionRecordScan

def SplitLaw : Prop :=
  ∀ bytes : Slice U8, core.slice.Slice.split_first bytes = ok
    (bytes.val.head?.map fun byte => (byte, bytes.drop 1#usize))

theorem mask_clear (byte : U8) : (byte &&& 128#u8) = 0#u8 ↔ byte.val < 128 := by
  obtain ⟨⟨bits⟩⟩ := byte
  change Fin 256 at bits
  fin_cases bits <;> decide

def continues (byte : U8) : Bool := decide (128 ≤ byte.val)
theorem dife_count (split : SplitLaw) (bytes : Slice U8) :
    proof_dife_count bytes ⦃ count => count.val = (bytes.val.takeWhile continues).length ⦄ := by
  rw [proof_dife_count.eq_def]
  simp only [split bytes, bind_ok]
  cases wire : bytes.val with
  | nil => simp [spec_ok]
  | cons byte tail =>
    simp only [List.head?_cons, Option.map_some, lift, bind_ok, mask_clear]
    by_cases low : byte.val < 128
    · have notMore : ¬ 128 ≤ byte.val := by omega
      simp [low, continues, notMore, spec_ok]
    · simp [low, continues, Nat.le_of_not_gt low]
      have shorter : (bytes.drop 1#usize).val.length < bytes.val.length := by simp [wire]
      apply spec_bind (dife_count split (bytes.drop 1#usize))
      intro count width
      have covered : count.val ≤ tail.length := by
        rw [width]
        simpa [wire] using (List.takeWhile_sublist (l := tail) continues).length_le
      have machine := bytes.property
      rw [wire, List.length_cons] at machine
      have one : (1#usize).val = 1 := rfl
      apply spec_mono (Usize.add_spec (by omega))
      intro next exact
      simp [width, wire] at exact
      omega
termination_by bytes.val.length

#print axioms dife_count

end ProductionRecordScan
