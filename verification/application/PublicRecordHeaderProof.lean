import RecordPublicConversion
import RecordHeaderProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_record m_bus_application_layer.data_information
open m_bus_application_layer.variable_user_data RecordParseConsumption

namespace PublicRecordHeader

noncomputable def publicRecord (data : Slice U8) : Option LongTplHeader → Result (core.result.Result DataRecord DataRecordError)
  | none => PublicRecordConversion.withoutHeader data
  | some header => PublicRecordConversion.withHeader (data, header)

theorem public_spec (data : Slice U8) (header : Option LongTplHeader)
    (post : core.result.Result DataRecord DataRecordError → Prop)
    (checked : DataRecord.parse data header 0#usize ⦃ fun (result, _) => post result ⦄) :
    publicRecord data header ⦃ post ⦄ := by
  cases header with
  | none =>
    apply spec_mono (PublicRecordConversion.without_header_spec data _ checked)
    rintro result ⟨_, resultSpec⟩
    exact resultSpec
  | some header =>
    apply spec_mono (PublicRecordConversion.with_header_spec data header _ checked)
    rintro result ⟨_, resultSpec⟩
    exact resultSpec

private theorem parse_error (data : Slice U8) (header : Option LongTplHeader) (error : DataRecordError)
    (parsed : DataRecord.parse data header 0#usize = ok (.Err error, Slice.len data)) :
    publicRecord data header = ok (.Err error) := by
  cases header with
  | none => simp [publicRecord, PublicRecordConversion.without_header, parsed]
  | some header => simp [publicRecord, PublicRecordConversion.with_header, parsed]

theorem raw_error (data : Slice U8) (header : Option LongTplHeader) (error : DataRecordError)
    (rejected : rawHeader data = ok (.Err error)) : publicRecord data header = ok (.Err error) :=
  parse_error data header error (RecordParseConsumption.raw_header_error data header 0#usize error rejected)

theorem empty (data : Slice U8) (header : Option LongTplHeader) (wire : data.val = []) :
    publicRecord data header = ok (.Err (.DataInformationError .NoData)) :=
  raw_error data header _ (raw_empty data wire)

theorem missing_vif (data : Slice U8) (header : Option LongTplHeader) (dif : U8)
    (wire : data.val = [dif]) (short : dif.val < 128) (ordinary : dif.val % 16 ≠ 15) :
    publicRecord data header = ok (.Err (.DataInformationError .DataTooShort)) :=
  raw_error data header _ (RecordParseConsumption.missing_vif data dif wire short ordinary)

theorem malformed_dife (data : Slice U8) (header : Option LongTplHeader)
    (dif : U8) (tail : List U8) (error : DataInformationError) (wire : data.val = dif :: tail)
    (extended : 128 ≤ dif.val) (failed : DataField.extensionLength 0 tail = .error error) :
    publicRecord data header = ok (.Err (.DataInformationError error)) :=
  raw_error data header _ (raw_dife_error data dif tail error wire extended failed)

private theorem header_error (data : Slice U8) (header : Option LongTplHeader) (raw : RawDataRecordHeader)
    (error : DataRecordError) (rawDecoded : rawHeader data = ok (.Ok raw))
    (failed : processedHeader raw = ok (.Err error)) :
    publicRecord data header = ok (.Err error) :=
  parse_error data header error (RecordParseConsumption.processed_header_error data header 0#usize raw error rawDecoded failed)

theorem vif_error (data : Slice U8) (header : Option LongTplHeader) (raw : RawDataRecordHeader)
    (vib : value_information.ValueInformationBlock) (error : DataInformationError)
    (rawDecoded : rawHeader data = ok (.Ok raw)) (present : raw.value_information_block = some vib)
    (failed : DateTimeCodingProof.decodeVif vib = ok (.Err error)) :
    publicRecord data header = ok (.Err (.DataInformationError error)) :=
  header_error data header raw _ rawDecoded (DateTimeCodingProof.processed_header_vif_error raw vib error present failed)

theorem dif_error (data : Slice U8) (header : Option LongTplHeader) (raw : RawDataRecordHeader)
    (vib : value_information.ValueInformationBlock) (vif : value_information.ValueInformation)
    (error : DataInformationError) (rawDecoded : rawHeader data = ok (.Ok raw))
    (present : raw.value_information_block = some vib)
    (readVif : DateTimeCodingProof.decodeVif vib = ok (.Ok vif))
    (failed : DateTimeCodingProof.decodeDif raw.data_information_block = ok (.Err error)) :
    publicRecord data header = ok (.Err (.DataInformationError error)) :=
  header_error data header raw _ rawDecoded
    (DateTimeCodingProof.processed_header_dif_error_with_vif raw vib vif error present readVif failed)

#print axioms vif_error
#print axioms dif_error

#print axioms empty
#print axioms missing_vif
#print axioms malformed_dife

end PublicRecordHeader
