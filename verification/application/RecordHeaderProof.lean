import RecordDateTimeCoding
import RecordParseConsumptionProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_record m_bus_application_layer.data_information
open m_bus_application_layer.variable_user_data RecordParseConsumption

namespace PublicRecordHeader

theorem ordinary_processed_header (raw : RawDataRecordHeader) (vib : value_information.ValueInformationBlock)
    (dif : DataInformation) (vif : value_information.ValueInformation)
    (present : raw.value_information_block = some vib)
    (readDif : DateTimeCodingProof.decodeDif raw.data_information_block = ok (.Ok dif))
    (readVif : DateTimeCodingProof.decodeVif vib = ok (.Ok vif))
    (nonDate : vib.value_information.data.val % 128 ≠ 0x6C)
    (nonDateTime : vib.value_information.data.val % 128 ≠ 0x6D) :
    processedHeader raw = ok (.Ok ⟨some dif, some vif⟩) := by
  simpa [processedHeader, DateTimeCodingProof.processHeader, DateTimeCodingProof.expected, nonDate, nonDateTime] using
    DateTimeCodingProof.processed_header_with_vif raw vib dif vif present readDif readVif

def simpleHeader (dif vif : U8) : RawDataRecordHeader :=
  ⟨⟨⟨dif⟩, none⟩, some ⟨⟨vif⟩, none, none⟩⟩

theorem simple_header_reads (data : Slice U8) (dif vif : U8) (payload : List U8)
    (wire : data.val = dif :: vif :: payload) (short : dif.val < 128)
    (ordinary : dif.val % 16 ≠ 15) (shortVif : vif.val < 128) (binary : vif ≠ 0x7C#u8) :
    rawHeader data = ok (.Ok (simpleHeader dif vif)) := by
  have other : vif ≠ 0xFC#u8 := by
    rintro rfl
    contradiction
  have checked := binary_raw_header data dif vif payload wire short ordinary ⟨binary, other⟩
  obtain ⟨result, computed, agrees⟩ : ∃ result, rawHeader data = ok result ∧ binaryRawAgrees dif vif payload result := by
    cases h : rawHeader data <;> simp_all
  rw [computed]
  cases result with
  | Err error =>
    cases error <;> simp [binaryRawAgrees, RecordValueHeader.binaryAgrees, Nat.not_le_of_lt shortVif] at agrees
  | Ok raw =>
    rcases raw with ⟨dib, block⟩
    obtain ⟨rfl, vib, rfl, first, plaintext, extensions⟩ := agrees
    rcases vib with ⟨⟨byte⟩, ext, text⟩
    simp [shortVif] at extensions
    cases first
    cases plaintext
    cases extensions
    rfl

def MetadataStagesReturn (data : Slice U8) (header : Option LongTplHeader) : Prop :=
  ∀ raw, rawHeader data = ok (.Ok raw) →
    DateTimeCodingProof.MetadataReturns raw ∧
      ∀ processed, processedHeader raw = ok (.Ok processed) →
        ∃ size : Usize, size.val = RecordHeaderSize.rawSize raw ∧
          ∃ fieldResult, (recordCoding processed).parse (data.drop size) header = ok fieldResult ∧
            match fieldResult with
            | .Err _ => True
            | .Ok field => size.val + field.size.val ≤ Usize.max

theorem terminates_iff_metadata_stages (data : Slice U8) (header : Option LongTplHeader)
    (prior : Usize) :
    (DataRecord.parse data header prior ⦃ _ => True ⦄) ↔ MetadataStagesReturn data header := by
  rw [terminates_iff_stages]
  constructor
  · intro stages raw decoded
    obtain ⟨result, returned, next⟩ := stages raw decoded
    refine ⟨DateTimeCodingProof.metadata_of_processed_header raw result returned, ?_⟩
    intro processed successful
    have same : result = .Ok processed := by simpa [returned] using successful
    subst result
    exact next
  · intro stages raw decoded
    obtain ⟨metadata, fields⟩ := stages raw decoded
    obtain ⟨result, returned⟩ := DateTimeCodingProof.processed_header_exists raw metadata
    refine ⟨result, returned, ?_⟩
    cases result with
    | Err _ => trivial
    | Ok processed => exact fields processed returned

#print axioms terminates_iff_metadata_stages

end PublicRecordHeader
