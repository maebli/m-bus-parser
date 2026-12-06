import RecordRecoveryProof
import RecordAssemblyProof
import RecordHeaderSizeProof
import RecordValueHeaderProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_record m_bus_application_layer.variable_user_data
open m_bus_application_layer.data_information

noncomputable section
namespace RecordParseConsumption

abbrev rawHeader := parse_raw_record_header
abbrev processedHeader := ProcessedDataRecordHeader.Insts.CoreConvertTryFromShared0RawDataRecordHeaderDataRecordError.try_from

theorem raw_header_error (data : Slice U8) (header : Option LongTplHeader) (prior : Usize)
    (error : DataRecordError) (rejected : rawHeader data = ok (.Err error)) :
    DataRecord.parse data header prior = ok (.Err error, Slice.len data) := by
  unfold DataRecord.parse
  simp [rejected]


private theorem raw_dif_error (data : Slice U8) (error : DataInformationError)
    (rejected : ∀ result, DataField.headerAgrees data.val result → result = .Err error) :
    rawHeader data = ok (.Err (.DataInformationError error)) := by
  have checked : rawHeader data ⦃ result => result = .Err (.DataInformationError error) ⦄ := by
    unfold rawHeader parse_raw_record_header
    apply spec_bind (DataField.header_correct data)
    intro result agreement
    rw [rejected result agreement]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      DataRecordError.Insts.CoreConvertFromDataInformationError.from, spec_ok]
  cases returned : rawHeader data with
  | ret result =>
    have same : result = .Err (.DataInformationError error) := by simpa [returned, spec_ok] using checked
    rw [same]
  | vis effect continuation => simp [returned] at checked
  | div => simp [returned] at checked

def specialHeaderAgrees (bytes : List U8) : core.result.Result RawDataRecordHeader DataRecordError → Prop
  | .Ok raw => raw.value_information_block = none ∧ DataField.headerAgrees bytes (.Ok raw.data_information_block)
  | .Err (.DataInformationError error) => DataField.headerAgrees bytes (.Err error)
  | .Err _ => False

private theorem decoded_dif (data : Slice U8) (first : U8) (tail : List U8)
    (wire : data.val = first :: tail) (dib : DataInformationBlock)
    (decoded : DataField.headerAgrees data.val (.Ok dib)) :
    dib.data_information_field.data = first ∧ RecordHeaderSize.difSize dib ≤ data.val.length := by
  rw [wire] at decoded ⊢
  by_cases simple : first.val < 128
  · simp [DataField.headerAgrees, simple] at decoded
    subst dib
    simp [RecordHeaderSize.difSize]
  · rcases dib with ⟨field, (_ | ext)⟩ <;>
      cases result : DataField.extensionLength 0 tail <;>
      simp [DataField.headerAgrees, simple, result] at decoded
    simp [RecordHeaderSize.difSize, decoded]
    omega

theorem raw_special (data : Slice U8) (first : U8) (tail : List U8)
    (wire : data.val = first :: tail) (special : first.val % 16 = 15) :
    rawHeader data ⦃ specialHeaderAgrees data.val ⦄ := by
  unfold rawHeader parse_raw_record_header
  apply spec_bind (DataField.header_correct data)
  intro outcome decoded
  cases outcome with
  | Err error =>
    simpa [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      DataRecordError.Insts.CoreConvertFromDataInformationError.from, spec_ok, specialHeaderAgrees] using decoded
  | Ok dib =>
    have ⟨firstByte, bound⟩ := decoded_dif data first tail wire dib decoded
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_bind (RecordHeaderSize.dif_size_exact dib (by scalar_tac))
    intro offset _
    have isSpecial := (DataField.specialFunction_correct dib.data_information_field).1
    simp [isSpecial, firstByte, special, specialHeaderAgrees, spec_ok, decoded]

#print axioms raw_special

theorem raw_empty (data : Slice U8) (empty : data.val = []) :
    rawHeader data = ok (.Err (.DataInformationError .NoData)) := by
  apply raw_dif_error
  intro result agreement
  simpa [DataField.headerAgrees, empty] using agreement

theorem raw_dife_error (data : Slice U8) (first : U8) (tail : List U8) (error : DataInformationError)
    (wire : data.val = first :: tail) (extension : 128 ≤ first.val)
    (malformed : DataField.extensionLength 0 tail = .error error) :
    rawHeader data = ok (.Err (.DataInformationError error)) := by
  apply raw_dif_error
  intro result agreement
  cases result with
  | Ok dib => simp [DataField.headerAgrees, wire, Nat.not_lt_of_ge extension, malformed] at agreement
  | Err actual =>
    simp [DataField.headerAgrees, wire, Nat.not_lt_of_ge extension, malformed] at agreement
    exact congrArg core.result.Result.Err agreement.symm

theorem parse_empty (data : Slice U8) (header : Option LongTplHeader) (prior : Usize)
    (empty : data.val = []) :
    DataRecord.parse data header prior = ok (.Err (.DataInformationError .NoData), Slice.len data) := by
  exact raw_header_error data header prior _ (raw_empty data empty)

theorem parse_dife_error (data : Slice U8) (header : Option LongTplHeader) (prior : Usize)
    (first : U8) (tail : List U8) (error : DataInformationError)
    (wire : data.val = first :: tail) (extension : 128 ≤ first.val)
    (malformed : DataField.extensionLength 0 tail = .error error) :
    DataRecord.parse data header prior = ok (.Err (.DataInformationError error), Slice.len data) := by
  exact raw_header_error data header prior _ (raw_dife_error data first tail error wire extension malformed)

theorem parse_dife_too_long (data : Slice U8) (header : Option LongTplHeader) (prior : Usize)
    (first : U8) (tail : List U8) (wire : data.val = first :: tail) (extension : 128 ≤ first.val)
    (excess : 11 ≤ (tail.takeWhile (fun byte => decide (128 ≤ byte.val))).length) :
    DataRecord.parse data header prior = ok (.Err (.DataInformationError .DataTooLong), Slice.len data) := by
  apply parse_dife_error data header prior first tail _ wire extension
  simp [DataField.extensionLength, excess]

theorem parse_dife_truncated (data : Slice U8) (header : Option LongTplHeader) (prior : Usize)
    (first : U8) (tail : List U8) (wire : data.val = first :: tail) (extension : 128 ≤ first.val)
    (unterminated : (tail.takeWhile (fun byte => decide (128 ≤ byte.val))).length = tail.length)
    (short : tail.length < 11) :
    DataRecord.parse data header prior = ok (.Err (.DataInformationError .DataTooShort), Slice.len data) := by
  apply parse_dife_error data header prior first tail _ wire extension
  simp [DataField.extensionLength, unterminated, Nat.not_le_of_gt short]

theorem processed_header_error (data : Slice U8) (header : Option LongTplHeader) (prior : Usize)
    (raw : RawDataRecordHeader) (error : DataRecordError)
    (rawDecoded : rawHeader data = ok (.Ok raw))
    (rejected : processedHeader raw = ok (.Err error)) :
    DataRecord.parse data header prior = ok (.Err error, Slice.len data) := by
  unfold DataRecord.parse
  simp [rawDecoded, rejected]

theorem header_beyond_data (data : Slice U8) (header : Option LongTplHeader) (prior : Usize)
    (raw : RawDataRecordHeader) (processed : ProcessedDataRecordHeader) (size : Usize)
    (rawDecoded : rawHeader data = ok (.Ok raw))
    (processedDecoded : processedHeader raw = ok (.Ok processed))
    (headerSize : size.val = RecordHeaderSize.rawSize raw) (oversized : data.val.length < size.val) :
    DataRecord.parse data header prior = ok (.Err .InsufficientData, Slice.len data) := by
  unfold DataRecord.parse
  simp [rawDecoded, processedDecoded, RecordHeaderSize.raw_size_returned raw size headerSize, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get, Nat.not_le_of_gt oversized,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

def recordCoding (header : ProcessedDataRecordHeader) : DataFieldCoding :=
  match header.data_information with
  | none => .SpecialFunctions .ManufacturerSpecific
  | some information => information.data_field_coding

private theorem borrow_information (info : Option DataInformation) :
    core.option.Option.as_ref info = ok info := by
  cases info <;> rfl

private theorem select_coding (header : ProcessedDataRecordHeader) :
    core.option.Option.map_or
      DataRecord.parse.closure.Insts.CoreOpsFunctionFnOnceTupleShared1DataInformationDataFieldCoding
      header.data_information (.SpecialFunctions .ManufacturerSpecific) () = ok (recordCoding header) := by
  rcases header with ⟨info, value⟩
  cases info <;> rfl

def decodedRecord (raw : RawDataRecordHeader) (processed : ProcessedDataRecordHeader)
    (field : Data) (bytes : List U8) : core.result.Result DataRecord DataRecordError → Prop
  | .Ok record => record.data_record_header = ⟨raw, processed⟩ ∧ record.data = field ∧ record.raw_bytes.val = bytes
  | .Err _ => False

theorem after_single_dif (data : Slice U8) (first : U8) (tail : List U8)
    (wire : data.val = first :: tail) (short : first.val < 128) (ordinary : first.val % 16 ≠ 15) :
    rawHeader data = Std.bind (RecordValueHeader.parse (data.drop 1#usize)) (fun outcome =>
      match outcome with
      | .Ok vib => ok (.Ok ⟨⟨⟨first⟩, none⟩, some vib⟩)
      | .Err error => ok (.Err (.DataInformationError error))) := by
  let dib : DataInformationBlock := ⟨⟨first⟩, none⟩
  have difOk : DataInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from data =
      ok (.Ok dib) := by
    have decoded := DataField.header_correct data
    cases found : DataInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from data with
    | ret value =>
      have result : value = .Ok dib := by simpa [found, DataField.headerAgrees, wire, short, dib] using decoded
      simp [result]
    | vis effect next => simp [found] at decoded
    | div => simp [found] at decoded
  have room : 1 ≤ data.val.length := by simp [wire]
  have size : dib.get_size = ok 1#usize := by
    have checked := RecordHeaderSize.dif_size_exact dib (by simp [dib, RecordHeaderSize.difSize]; scalar_tac)
    cases result : dib.get_size with
    | ret n =>
      have same : n.val = (1#usize).val := by simpa [result, dib, RecordHeaderSize.difSize] using checked
      exact congrArg ok (UScalar.eq_of_val_eq same)
    | vis effect k => simp [result] at checked
    | div => simp [result] at checked
  have coding := (DataField.specialFunction_correct dib.data_information_field).1
  unfold rawHeader parse_raw_record_header
  simp [difOk, size, coding, dib, ordinary, core.result.Result.Insts.CoreOpsTry.branch,
    core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, room, core.option.Option.ok_or,
    RecordValueHeader.parse]
  apply congrArg
  funext result
  cases result <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    DataRecordError.Insts.CoreConvertFromDataInformationError.from]

theorem missing_vif (data : Slice U8) (first : U8) (wire : data.val = [first])
    (short : first.val < 128) (ordinary : first.val % 16 ≠ 15) :
    rawHeader data = ok (.Err (.DataInformationError .DataTooShort)) := by
  rw [after_single_dif data first [] wire short ordinary,
    RecordValueHeader.empty_rejected _ (by simp [wire])]
  simp

theorem missing_vif_record (data : Slice U8) (header : Option LongTplHeader) (prior : Usize)
    (first : U8) (wire : data.val = [first]) (short : first.val < 128) (ordinary : first.val % 16 ≠ 15) :
    DataRecord.parse data header prior = ok (.Err (.DataInformationError .DataTooShort), data.len) :=
  raw_header_error _ _ _ _ (missing_vif data first wire short ordinary)

def binaryRawAgrees (dif vif : U8) (tail : List U8) :
    core.result.Result RawDataRecordHeader DataRecordError → Prop
  | .Ok raw => raw.data_information_block = ⟨⟨dif⟩, none⟩ ∧ ∃ block,
      raw.value_information_block = some block ∧ RecordValueHeader.binaryAgrees vif tail (.Ok block)
  | .Err (.DataInformationError error) => RecordValueHeader.binaryAgrees vif tail (.Err error)
  | .Err _ => False

theorem binary_raw_header (data : Slice U8) (dif vif : U8) (tail : List U8)
    (wire : data.val = dif :: vif :: tail) (short : dif.val < 128) (ordinary : dif.val % 16 ≠ 15)
    (binary : vif ≠ 0x7C#u8 ∧ vif ≠ 0xFC#u8) :
    rawHeader data ⦃ binaryRawAgrees dif vif tail ⦄ := by
  rw [after_single_dif data dif (vif :: tail) wire short ordinary]
  apply spec_bind (RecordValueHeader.binary_correct _ vif tail (by simp [wire]) binary)
  intro result agreement
  cases result <;> simpa [binaryRawAgrees, spec_ok] using agreement

#print axioms binary_raw_header
#print axioms missing_vif_record

def rawAgrees (bytes : List U8) (result : core.result.Result RawDataRecordHeader DataRecordError) : Prop :=
  (∃ error, DataField.headerAgrees bytes (.Err error) ∧ result = .Err (.DataInformationError error)) ∨
  ∃ dib, DataField.headerAgrees bytes (.Ok dib) ∧
    if dib.data_information_field.data.val % 16 = 15 then result = .Ok ⟨dib, none⟩
    else
      match result with
      | .Ok raw => raw.data_information_block = dib ∧ ∃ vib, raw.value_information_block = some vib ∧
          RecordValueHeader.headerAgrees (bytes.drop (RecordHeaderSize.difSize dib)) (.Ok vib)
      | .Err (.DataInformationError error) =>
          RecordValueHeader.headerAgrees (bytes.drop (RecordHeaderSize.difSize dib)) (.Err error)
      | .Err _ => False

theorem raw_correct (data : Slice U8) :
    rawHeader data ⦃ rawAgrees data.val ⦄ := by
  unfold rawHeader parse_raw_record_header
  apply spec_bind (DataField.header_correct data)
  intro parsed decoded
  cases parsed with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      DataRecordError.Insts.CoreConvertFromDataInformationError.from, spec_ok]
    exact Or.inl ⟨error, decoded, rfl⟩
  | Ok dib =>
    have fits : RecordHeaderSize.difSize dib ≤ data.val.length := by
      cases wire : data.val with
      | nil => simp [DataField.headerAgrees, wire] at decoded
      | cons first tail => simpa [wire] using (decoded_dif data first tail wire dib decoded).2
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_bind (RecordHeaderSize.dif_size_exact dib (by scalar_tac))
    intro offset exactSize
    have inside : offset.val ≤ data.val.length := by omega
    rw [(DataField.specialFunction_correct dib.data_information_field).1]
    by_cases special : dib.data_information_field.data.val % 16 = 15
    · simp [special, spec_ok]
      exact Or.inr ⟨dib, decoded, by simp [special]⟩
    · simp [special, core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
        inside, core.option.Option.ok_or]
      apply spec_bind (RecordValueHeader.parse_correct (data.drop offset))
      intro value agreement
      cases value with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          DataRecordError.Insts.CoreConvertFromDataInformationError.from, spec_ok]
        exact Or.inr ⟨dib, decoded, by simpa [special, exactSize] using agreement⟩
      | Ok vib =>
        simp [spec_ok]
        exact Or.inr ⟨dib, decoded, by simpa [special, exactSize] using agreement⟩

theorem header_bounds (data : Slice U8) (raw : RawDataRecordHeader)
    (agreed : rawAgrees data.val (.Ok raw)) :
    0 < RecordHeaderSize.rawSize raw ∧ RecordHeaderSize.rawSize raw ≤ data.val.length := by
  obtain ⟨_, _, bad⟩ | ⟨dib, decoded, result⟩ := agreed
  · contradiction
  have difFits : RecordHeaderSize.difSize dib ≤ data.val.length := by
    cases wire : data.val with
    | nil => simp [DataField.headerAgrees, wire] at decoded
    | cons first tail => simpa [wire] using (decoded_dif data first tail wire dib decoded).2
  have difPositive : 0 < RecordHeaderSize.difSize dib := by unfold RecordHeaderSize.difSize; omega
  split at result
  · cases result
    simpa [RecordHeaderSize.rawSize] using And.intro difPositive difFits
  · obtain ⟨same, vib, present, value⟩ := result
    have vifFits := RecordValueHeader.size_le_input _ _ value
    rw [List.length_drop] at vifFits
    simp [RecordHeaderSize.rawSize, same, present]
    omega

theorem accepted_header_bounds (data : Slice U8) (raw : RawDataRecordHeader)
    (accepted : rawHeader data = ok (.Ok raw)) :
    0 < RecordHeaderSize.rawSize raw ∧ RecordHeaderSize.rawSize raw ≤ data.val.length := by
  have checked := raw_correct data
  rw [accepted] at checked
  exact header_bounds data raw ((spec_ok _).mp checked)

theorem field_error (data : Slice U8) (header : Option LongTplHeader) (prior : Usize)
    (raw : RawDataRecordHeader) (processed : ProcessedDataRecordHeader) (size : Usize)
    (error : DataRecordError)
    (rawDecoded : rawHeader data = ok (.Ok raw))
    (processedDecoded : processedHeader raw = ok (.Ok processed))
    (headerSize : size.val = RecordHeaderSize.rawSize raw)
    (fieldRejected : (recordCoding processed).parse (data.drop size) header = ok (.Err error)) :
    DataRecord.parse data header prior ⦃ fun (result, used) =>
      result = .Err error ∧ used.val =
        RecordRecovery.expected (RecordSize.declaredSize (recordCoding processed) (data.val.drop size.val))
          size.val data.val.length ⦄ := by
  have fits : size.val ≤ data.val.length := headerSize ▸ (accepted_header_bounds data raw rawDecoded).2
  unfold DataRecord.parse
  simp [rawDecoded, processedDecoded, RecordHeaderSize.raw_size_returned raw size headerSize, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get, fits,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    borrow_information, select_coding, fieldRejected]
  apply spec_bind (RecordRecovery.failed_size_correct (recordCoding processed) (data.drop size) size (Slice.len data))
  intro used exactLength
  simpa [Slice.len, spec_ok] using exactLength

theorem successful_consumption (data : Slice U8) (header : Option LongTplHeader) (prior : Usize)
    (raw : RawDataRecordHeader) (processed : ProcessedDataRecordHeader) (size : Usize)
    (field : Data)
    (rawDecoded : rawHeader data = ok (.Ok raw))
    (processedDecoded : processedHeader raw = ok (.Ok processed))
    (headerSize : size.val = RecordHeaderSize.rawSize raw)
    (fieldDecoded : (recordCoding processed).parse (data.drop size) header = ok (.Ok field))
    (addFits : size.val + field.size.val ≤ Usize.max) :
    DataRecord.parse data header prior ⦃ fun (result, used) =>
      decodedRecord raw processed field (data.val.take (size.val + field.size.val)) result ∧
      used.val = min (size.val + field.size.val) data.val.length ⦄ := by
  have fits : size.val ≤ data.val.length := headerSize ▸ (accepted_header_bounds data raw rawDecoded).2
  unfold DataRecord.parse
  simp [rawDecoded, processedDecoded, RecordHeaderSize.raw_size_returned raw size headerSize, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get, fits,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    borrow_information, select_coding, fieldDecoded, Data.get_size]
  step
  by_cases totalFits : i1.val ≤ data.val.length
  · have sumFits : size.val + field.size.val ≤ data.val.length := by omega
    simp [core.slice.index.SliceIndexRangeToUsizeSlice.get, sumFits, lift,
      core.option.Option.unwrap_or, RecordAssembly.assemble_correct, decodedRecord, spec_ok, Slice.len, i1_post]
  · simp [core.slice.index.SliceIndexRangeToUsizeSlice.get, totalFits, lift,
      core.option.Option.unwrap_or, RecordAssembly.assemble_correct, decodedRecord, spec_ok, Slice.len,
      Nat.min_eq_right (by omega : data.val.length ≤ size.val + field.size.val)]
    omega

theorem reserved_field_error (data : Slice U8) (header : Option LongTplHeader) (prior : Usize)
    (raw : RawDataRecordHeader) (processed : ProcessedDataRecordHeader) (size : Usize)
    (error : DataRecordError)
    (rawDecoded : rawHeader data = ok (.Ok raw))
    (processedDecoded : processedHeader raw = ok (.Ok processed))
    (headerSize : size.val = RecordHeaderSize.rawSize raw)
    (reserved : recordCoding processed = .SpecialFunctions .Reserved)
    (fieldRejected : (DataFieldCoding.SpecialFunctions .Reserved).parse (data.drop size) header =
      ok (.Err error)) :
    DataRecord.parse data header prior ⦃ fun (result, used) =>
      result = .Err error ∧ used.val = data.val.length ⦄ := by
  have rejected : (recordCoding processed).parse (data.drop size) header = ok (.Err error) := by
    simpa only [reserved] using fieldRejected
  simpa [reserved, RecordSize.declaredSize, RecordRecovery.expected] using
    field_error data header prior raw processed size error rawDecoded processedDecoded headerSize rejected

#print axioms accepted_header_bounds

#print axioms raw_correct

#print axioms raw_header_error
#print axioms parse_empty
#print axioms parse_dife_error
#print axioms parse_dife_too_long
#print axioms parse_dife_truncated
#print axioms processed_header_error
#print axioms header_beyond_data
#print axioms field_error
#print axioms successful_consumption
#print axioms reserved_field_error

private def returnedBytes (data : Slice U8) (used : Usize) :
    core.result.Result DataRecord DataRecordError → Prop
  | .Err _ => True
  | .Ok record =>
    record.raw_bytes.val = data.val.take
      (RecordHeaderSize.rawSize record.data_record_header.raw_data_record_header + record.data.size.val) ∧
    used.val = record.raw_bytes.val.length

private theorem addition_fits_of_return (size fieldSize total : Usize) (added : size + fieldSize = ok total) :
    size.val + fieldSize.val ≤ Usize.max := by
  have addition := UScalar.add_equiv size fieldSize
  rw [added] at addition
  have exactSize := addition.2.1
  scalar_tac

private theorem returned_spec (data : Slice U8) (header : Option LongTplHeader) (prior used : Usize)
    (result : core.result.Result DataRecord DataRecordError)
    (returned : DataRecord.parse data header prior = ok (result, used)) :
    (used.val ≤ data.val.length ∧ (0 < data.val.length → 0 < used.val)) ∧ returnedBytes data used result := by
  unfold DataRecord.parse at returned
  obtain ⟨rawResult, rawDecoded, afterRaw⟩ := DataField.bind_returns returned
  cases rawResult with
  | Err error =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective afterRaw)
    simp [Slice.len, returnedBytes]
  | Ok raw =>
    obtain ⟨processedResult, processedDecoded, afterProcessed⟩ := DataField.bind_returns afterRaw
    cases processedResult with
    | Err error =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective afterProcessed)
      simp [Slice.len, returnedBytes]
    | Ok processed =>
      obtain ⟨size, headerSize, afterSize⟩ := DataField.bind_returns afterProcessed
      have ⟨positive, bound⟩ := accepted_header_bounds data raw rawDecoded
      have exactSize := RecordHeaderSize.raw_size_exact raw (by scalar_tac)
      rw [headerSize] at exactSize
      have sized : size.val = RecordHeaderSize.rawSize raw := by simpa [spec_ok] using exactSize
      have fits : size.val ≤ data.val.length := sized ▸ bound
      simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
        fits, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        borrow_information, select_coding, bind_ok] at afterSize
      obtain ⟨fieldResult, fieldDecoded, afterField⟩ := DataField.bind_returns afterSize
      cases fieldResult with
      | Err error =>
        obtain ⟨recovered, recoveredSize, done⟩ := DataField.bind_returns afterField
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
        have recovery := RecordRecovery.progress (recordCoding processed) (data.drop size) size (Slice.len data)
        rw [recoveredSize] at recovery
        exact ⟨by simpa [Slice.len, spec_ok] using recovery, trivial⟩
      | Ok field =>
        simp only [Data.get_size, bind_ok] at afterField
        obtain ⟨total, added, _⟩ := DataField.bind_returns afterField
        have addFits := addition_fits_of_return size field.size total added
        have consumed := successful_consumption data header prior raw processed size field
          rawDecoded processedDecoded sized fieldDecoded addFits
        rw [show DataRecord.parse data header prior = ok (result, used) from returned] at consumed
        obtain ⟨recordAgrees, length⟩ := (spec_ok _).mp consumed
        refine ⟨by omega, ?_⟩
        cases result with
        | Err _ => contradiction
        | Ok record =>
          obtain ⟨sameHeader, sameField, bytes⟩ := recordAgrees
          simpa [returnedBytes, sameHeader, sameField, bytes, sized] using length

theorem returned_consumption (data : Slice U8) (header : Option LongTplHeader) (prior used : Usize)
    (result : core.result.Result DataRecord DataRecordError)
    (returned : DataRecord.parse data header prior = ok (result, used)) :
    used.val ≤ data.val.length ∧ (0 < data.val.length → 0 < used.val) :=
  (returned_spec data header prior used result returned).1

theorem successful_bytes (data : Slice U8) (header : Option LongTplHeader) (prior used : Usize)
    (record : DataRecord) (returned : DataRecord.parse data header prior = ok (.Ok record, used)) :
    record.raw_bytes.val = data.val.take
      (RecordHeaderSize.rawSize record.data_record_header.raw_data_record_header + record.data.size.val) ∧
    used.val = record.raw_bytes.val.length :=
  (returned_spec data header prior used (.Ok record) returned).2

def StagesReturn (data : Slice U8) (header : Option LongTplHeader) : Prop :=
  ∀ raw, rawHeader data = ok (.Ok raw) →
    ∃ processedResult, processedHeader raw = ok processedResult ∧
      match processedResult with
      | .Err _ => True
      | .Ok processed =>
        ∃ size : Usize, size.val = RecordHeaderSize.rawSize raw ∧
          ∃ fieldResult, (recordCoding processed).parse (data.drop size) header = ok fieldResult ∧
            match fieldResult with
            | .Err _ => True
            | .Ok field => size.val + field.size.val ≤ Usize.max

private theorem stages_of_return (data : Slice U8) (header : Option LongTplHeader) (prior used : Usize)
    (result : core.result.Result DataRecord DataRecordError)
    (returned : DataRecord.parse data header prior = ok (result, used)) : StagesReturn data header := by
  intro raw rawDecoded
  unfold DataRecord.parse at returned
  change parse_raw_record_header data = ok (.Ok raw) at rawDecoded
  simp only [rawDecoded, bind_ok] at returned
  obtain ⟨processedResult, processedDecoded, afterProcessed⟩ := DataField.bind_returns returned
  refine ⟨processedResult, processedDecoded, ?_⟩
  cases processedResult with
  | Err _ => trivial
  | Ok processed =>
    obtain ⟨size, headerSize, afterSize⟩ := DataField.bind_returns afterProcessed
    have headerBound := (accepted_header_bounds data raw rawDecoded).2
    have exactSize := RecordHeaderSize.raw_size_exact raw (by scalar_tac)
    rw [headerSize, spec_ok] at exactSize
    have fits : size.val ≤ data.val.length := exactSize ▸ headerBound
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
      fits, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      borrow_information, select_coding, bind_ok] at afterSize
    obtain ⟨fieldResult, fieldDecoded, afterField⟩ := DataField.bind_returns afterSize
    refine ⟨size, exactSize, fieldResult, fieldDecoded, ?_⟩
    cases fieldResult with
    | Err _ => trivial
    | Ok field =>
      simp only [Data.get_size, bind_ok] at afterField
      obtain ⟨total, added, _⟩ := DataField.bind_returns afterField
      exact addition_fits_of_return size field.size total added

theorem terminates_of_stages (data : Slice U8) (header : Option LongTplHeader) (prior : Usize)
    (stages : StagesReturn data header) : DataRecord.parse data header prior ⦃ _ => True ⦄ := by
  have rawChecked := raw_correct data
  cases rawDecoded : rawHeader data with
  | vis effect continuation => simp [rawDecoded] at rawChecked
  | div => simp [rawDecoded] at rawChecked
  | ret rawResult =>
    cases rawResult with
    | Err error =>
      rw [raw_header_error data header prior error rawDecoded]
      simp
    | Ok raw =>
      obtain ⟨processedResult, processedDecoded, finished⟩ := stages raw rawDecoded
      cases processedResult with
      | Err error =>
        rw [processed_header_error data header prior raw error rawDecoded processedDecoded]
        simp
      | Ok processed =>
        obtain ⟨size, headerSize, fieldResult, fieldDecoded, fits⟩ := finished
        cases fieldResult with
        | Err error =>
          exact spec_mono (field_error data header prior raw processed size error rawDecoded processedDecoded
            headerSize fieldDecoded) (fun _ _ => trivial)
        | Ok field =>
          exact spec_mono (successful_consumption data header prior raw processed size field rawDecoded processedDecoded
            headerSize fieldDecoded fits) (fun _ _ => trivial)

theorem terminates_iff_stages (data : Slice U8) (header : Option LongTplHeader) (prior : Usize) :
    (DataRecord.parse data header prior ⦃ _ => True ⦄) ↔ StagesReturn data header := by
  refine ⟨?_, terminates_of_stages data header prior⟩
  intro checked
  cases returned : DataRecord.parse data header prior with
  | vis effect continuation => simp [returned] at checked
  | div => simp [returned] at checked
  | ret result =>
    obtain ⟨value, used⟩ := result
    exact stages_of_return data header prior used value returned

#print axioms terminates_iff_stages

#print axioms successful_bytes
#print axioms returned_consumption

end RecordParseConsumption
