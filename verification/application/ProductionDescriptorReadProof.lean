import ProductionConsumption
import ProductionHeaderSizeProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.compact m_bus_application_layer.data_record m_bus_application_layer.variable_user_data

namespace ProductionDescriptors

noncomputable abbrev rawHeader := RawDataRecordHeader.Insts.CoreConvertTryFromSharedASliceU8DataRecordError.try_from
noncomputable abbrev processHeader := ProcessedDataRecordHeader.Insts.CoreConvertTryFromShared0RawDataRecordHeaderDataRecordError.try_from

theorem bind_returned {α β : Type} {act : Result α} {continuation : α → Result β} {value : β}
    (returned : Std.bind act continuation = ok value) :
    ∃ x, act = ok x ∧ continuation x = ok value := by
  cases act with
  | ret x => exact ⟨x, rfl, by simpa using returned⟩
  | vis e k => simp at returned
  | div => simp at returned

theorem bad_raw (data : Slice U8) (error : DataRecordError)
    (rejected : rawHeader data = ok (.Err error)) :
    read_descriptor data = ok (.Err error) := by
  simp [read_descriptor, rejected, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

theorem bad_metadata (data : Slice U8) (raw : RawDataRecordHeader) (error : DataRecordError)
    (decoded : rawHeader data = ok (.Ok raw)) (rejected : processHeader raw = ok (.Err error)) :
    read_descriptor data = ok (.Err error) := by
  simp [read_descriptor, decoded, rejected, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

theorem parsed (data : Slice U8) (raw : RawDataRecordHeader) (header : ProcessedDataRecordHeader) (size : Usize)
    (decoded : rawHeader data = ok (.Ok raw)) (processed : processHeader raw = ok (.Ok header))
    (sized : raw.get_size = ok size) :
    read_descriptor data ⦃ result =>
      if size.val ≤ data.val.length then
        match result with
        | .Ok (record, rest) => record.header = header ∧ record.raw_bytes.val = data.val.take size.val ∧
            rest.val = data.val.drop size.val
        | .Err _ => False
      else result = .Err .InsufficientData ⦄ := by
  by_cases fits : size.val ≤ data.val.length <;>
    simp [read_descriptor, decoded, processed, sized, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
      core.slice.index.SliceIndexRangeFromUsizeSlice.get, Slice.length, fits, Slice.drop, List.slice, spec_ok]

def afterStep (outcome : core.result.Result (FormatRecord × Slice U8) DataRecordError) :
    Option (core.result.Result FormatRecord DataRecordError) × FormatRecords :=
  match outcome with
  | .Ok (record, remaining) => (some (.Ok record), ⟨remaining⟩)
  | .Err error => (some (.Err error), ⟨(Std.Array.empty U8).to_slice⟩)

theorem successful_read (data : Slice U8) (record : FormatRecord) (rest : Slice U8)
    (returned : read_descriptor data = ok (.Ok (record, rest))) :
    0 < record.raw_bytes.val.length ∧ record.raw_bytes.val ++ rest.val = data.val ∧
      rest.val.length < data.val.length := by
  have stages := returned
  unfold read_descriptor at stages
  obtain ⟨rawResult, rawRun, afterRaw⟩ := bind_returned stages
  cases rawResult with
  | Err err => rw [bad_raw data err rawRun] at returned; simp at returned
  | Ok raw =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at afterRaw
    obtain ⟨processed, headerRun, afterHeader⟩ := bind_returned afterRaw
    cases processed with
    | Err err => rw [bad_metadata data raw err rawRun headerRun] at returned; simp at returned
    | Ok header =>
      simp only [bind_ok] at afterHeader
      obtain ⟨size, sizeRun, _⟩ := bind_returned afterHeader
      have positive := ProductionHeaderSize.positive_header_size raw size sizeRun
      have fields := parsed data raw header size rawRun headerRun sizeRun
      rw [returned] at fields
      by_cases fits : size.val ≤ data.val.length
      · simp only [spec_ok, fits, ↓reduceIte] at fields
        rw [fields.2.1, fields.2.2]
        simp [List.length_take, Nat.min_eq_left fits, positive, List.take_append_drop]
        omega
      · simp [fits] at fields

#print axioms successful_read
#print axioms bad_raw
#print axioms bad_metadata
#print axioms parsed

end ProductionDescriptors
