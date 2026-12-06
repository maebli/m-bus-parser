import DescriptorReadOnExpand

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.compact m_bus_application_layer.data_record m_bus_application_layer.variable_user_data

namespace ProductionDescriptors

noncomputable abbrev projectedNext := FormatRecords.Insts.CoreIterTraitsIteratorIteratorResultFormatRecordDataRecordError.next

private theorem projected_empty (cursor : FormatRecords) (empty : cursor.remaining.val = []) :
    projectedNext cursor = ok (none, cursor) := by
  simp [projectedNext, FormatRecords.Insts.CoreIterTraitsIteratorIteratorResultFormatRecordDataRecordError.next,
    core.slice.Slice.is_empty, empty, Slice.length]

private theorem projected_of_read (input : Slice U8)
    (outcome : core.result.Result (FormatRecord × Slice U8) DataRecordError)
    (present : input.val ≠ []) (evaluated : read_descriptor input = ok outcome) :
    projectedNext ⟨input⟩ = ok (afterStep outcome) := by
  have nonzero : input.length ≠ 0 := by simpa [Slice.length] using present
  cases outcome with
  | Ok pair =>
    obtain ⟨record, rest⟩ := pair
    simp [projectedNext, FormatRecords.Insts.CoreIterTraitsIteratorIteratorResultFormatRecordDataRecordError.next,
      core.slice.Slice.is_empty, nonzero, evaluated, afterStep]
  | Err error =>
    simp [projectedNext, FormatRecords.Insts.CoreIterTraitsIteratorIteratorResultFormatRecordDataRecordError.next,
      core.slice.Slice.is_empty, nonzero, evaluated, afterStep, lift]

theorem projected_progress (cursor remaining : FormatRecords) (record : FormatRecord)
    (returned : projectedNext cursor = ok (some (.Ok record), remaining)) :
    0 < record.raw_bytes.val.length ∧ record.raw_bytes.val ++ remaining.remaining.val = cursor.remaining.val ∧
      remaining.remaining.val.length < cursor.remaining.val.length := by
  by_cases empty : cursor.remaining.val = []
  · rw [projected_empty cursor empty] at returned
    simp at returned
  · have stages := returned
    unfold projectedNext FormatRecords.Insts.CoreIterTraitsIteratorIteratorResultFormatRecordDataRecordError.next at stages
    have nonzero : cursor.remaining.length ≠ 0 := by simpa [Slice.length] using empty
    simp only [core.slice.Slice.is_empty, bind_ok, decide_eq_true_eq, nonzero, ↓reduceIte] at stages
    obtain ⟨outcome, read, _⟩ := bind_returned stages
    have projected := projected_of_read cursor.remaining outcome empty read
    have same : FormatRecords.mk cursor.remaining = cursor := by cases cursor; rfl
    rw [same, returned] at projected
    cases outcome with
    | Err error => simp [afterStep] at projected
    | Ok pair =>
      obtain ⟨decoded, rest⟩ := pair
      simp [afterStep] at projected
      obtain ⟨rfl, rfl⟩ := projected
      exact successful_read _ _ _ read

theorem projected_exact_split (cursor remaining : FormatRecords) (record : FormatRecord)
    (returned : projectedNext cursor = ok (some (.Ok record), remaining)) :
    0 < record.raw_bytes.val.length ∧
      record.raw_bytes.val = cursor.remaining.val.take record.raw_bytes.val.length ∧
      remaining.remaining.val = cursor.remaining.val.drop record.raw_bytes.val.length ∧
      remaining.remaining.val.length < cursor.remaining.val.length := by
  obtain ⟨positive, partition, smaller⟩ := projected_progress cursor remaining record returned
  refine ⟨positive, ?_, ?_, smaller⟩
  · rw [← partition]
    simp
  · rw [← partition]
    simp

def DescriptorStages (input : Slice U8) : Prop :=
  ∃ rawResult, rawHeader input = ok rawResult ∧
    match rawResult with
    | .Err _ => True
    | .Ok raw =>
      ∃ metadata, processHeader raw = ok metadata ∧
        match metadata with
        | .Err _ => True
        | .Ok _ => ∃ size, raw.get_size = ok size

theorem read_returns (input : Slice U8) (stages : DescriptorStages input) :
    ∃ outcome, read_descriptor input = ok outcome := by
  obtain ⟨rawResult, rawRun, rest⟩ := stages
  cases rawResult with
  | Err error => exact ⟨_, bad_raw input error rawRun⟩
  | Ok raw =>
    obtain ⟨metadata, metadataRun, sized⟩ := rest
    cases metadata with
    | Err error => exact ⟨_, bad_metadata input raw error rawRun metadataRun⟩
    | Ok header =>
      obtain ⟨size, sizeRun⟩ := sized
      have total := parsed input raw header size rawRun metadataRun sizeRun
      generalize returned : read_descriptor input = value at total ⊢
      cases value with
      | ret value => exact ⟨value, rfl⟩
      | vis e k => exact False.elim ((spec_vis e k).mp total)
      | div => exact False.elim (spec_div.mp total)

theorem projected_returns (cursor : FormatRecords)
    (stages : cursor.remaining.val ≠ [] → DescriptorStages cursor.remaining) :
    ∃ outcome, projectedNext cursor = ok outcome := by
  by_cases empty : cursor.remaining.val = []
  · exact ⟨_, projected_empty cursor empty⟩
  · obtain ⟨result, eval⟩ := read_returns cursor.remaining (stages empty)
    exact ⟨_, projected_of_read cursor.remaining result empty eval⟩

#print axioms projected_progress
#print axioms projected_exact_split
#print axioms read_returns
#print axioms projected_returns

end ProductionDescriptors
