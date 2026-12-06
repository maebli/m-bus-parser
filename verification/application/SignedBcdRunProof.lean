import RecordIteratorProof
import SignedBcdRecordCoreProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.variable_user_data

namespace SignedBcdRecord

def recordsBytes (records : List (Fin 10 × Fin 100)) : List U8 :=
  records.flatMap (fun (digit, pair) => recordBytes digit pair)

private theorem complete_errors_from (data : Slice U8) (cursor : Usize)
    (records : List (Fin 10 × Fin 100)) (tail : List U8)
    (wire : data.val.drop cursor.val = recordsBytes records ++ tail)
    (within : cursor.val ≤ data.val.length) (skipped : ∀ byte ∈ tail, DataField.skippedDif byte)
    (metadata : FourDigitBcd.VolumeMetadata) :
    RecordIterator.CompleteRun data none cursor (List.replicate records.length (.Err invalidSign)) data.len := by
  induction records generalizing cursor with
  | nil =>
    have stopped := DataField.skipped_suffix_returns_none data none cursor within
      (by simpa [wire, recordsBytes] using skipped)
    apply RecordIterator.CompleteRun.stop
    cases returned : next_record data none cursor with
    | ret result =>
      rw [returned, spec_ok] at stopped
      exact congrArg ok stopped
    | vis effect continuation => simp [returned] at stopped
    | div => simp [returned] at stopped
  | cons record rest ih =>
    obtain ⟨digit, pair⟩ := record
    have remaining : data.val.drop cursor.val = recordBytes digit pair ++ (recordsBytes rest ++ tail) := by
      simpa [recordsBytes, List.append_assoc] using wire
    have checked := step_without_header data cursor digit pair (recordsBytes rest ++ tail) remaining metadata
    cases returned : next_record data none cursor with
    | ret value =>
      obtain ⟨item, next⟩ := value
      rw [returned, spec_ok] at checked
      obtain ⟨rfl, _, suffix⟩ := checked
      have nextWithin := (RecordIterator.returned_progress data none cursor next (.Err invalidSign) returned).2
      exact RecordIterator.CompleteRun.yieldRecord returned (ih next suffix nextWithin)
    | vis effect continuation => simp [returned] at checked
    | div => simp [returned] at checked

theorem complete_errors (data : Slice U8) (records : List (Fin 10 × Fin 100)) (tail : List U8)
    (wire : data.val = recordsBytes records ++ tail)
    (skipped : ∀ byte ∈ tail, DataField.skippedDif byte) (metadata : FourDigitBcd.VolumeMetadata) :
    RecordIterator.CompleteRun data none 0#usize (List.replicate records.length (.Err invalidSign)) data.len :=
  complete_errors_from data 0#usize records tail (by simpa using wire) (by simp) skipped metadata

#print axioms complete_errors

end SignedBcdRecord
