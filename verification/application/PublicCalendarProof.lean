import RecordCalendarProof
import PublicRecordHeaderProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_record m_bus_application_layer.data_information
open m_bus_application_layer.variable_user_data RecordParseConsumption

open PublicRecordHeader

namespace PublicCalendar

def LayoutMatches (layout : RecordCalendar.Layout) (vif : U8) (coding : DataFieldCoding) : Prop :=
  match layout with
  | .typeG => vif.val % 128 = 0x6C
  | .typeF => vif.val % 128 = 0x6D ∧ coding ≠ .Integer24Bit ∧ coding ≠ .Integer48Bit
  | .typeJ => vif.val % 128 = 0x6D ∧ coding = .Integer24Bit
  | .typeI => vif.val % 128 = 0x6D ∧ coding = .Integer48Bit

private theorem selected (layout : RecordCalendar.Layout) (vif : U8) (coding : DataFieldCoding)
    (matchesLayout : LayoutMatches layout vif coding) :
    DateTimeCodingProof.expected vif coding = layout.coding := by
  cases layout with
  | typeG =>
    change vif.val % 128 = 0x6C at matchesLayout
    simp [DateTimeCodingProof.expected, matchesLayout, RecordCalendar.Layout.coding]
  | typeF =>
    obtain ⟨tag, shortTime, longTime⟩ := matchesLayout
    cases coding <;> simp_all [DateTimeCodingProof.expected, RecordCalendar.Layout.coding]
  | typeJ | typeI =>
    obtain ⟨tag, rfl⟩ := matchesLayout
    simp [DateTimeCodingProof.expected, RecordCalendar.Layout.coding, tag]

def recordHeader (dif : DataInformation) (vif : value_information.ValueInformation)
    (layout : RecordCalendar.Layout) : ProcessedDataRecordHeader :=
  ⟨some { dif with data_field_coding := layout.coding }, some vif⟩

theorem parse (layout : RecordCalendar.Layout) (data : Slice U8) (header : Option LongTplHeader)
    (raw : RawDataRecordHeader) (vib : value_information.ValueInformationBlock)
    (dif : DataInformation) (vif : value_information.ValueInformation)
    (readRaw : rawHeader data = ok (.Ok raw)) (present : raw.value_information_block = some vib)
    (readDif : DateTimeCodingProof.decodeDif raw.data_information_block = ok (.Ok dif))
    (readVif : DateTimeCodingProof.decodeVif vib = ok (.Ok vif))
    (tag : LayoutMatches layout vib.value_information.data dif.data_field_coding) :
    publicRecord data header
      ⦃ result => ∃ used, RecordCalendar.outcome layout raw (recordHeader dif vif layout)
        data.val (RecordHeaderSize.rawSize raw) (result, used) ⦄ := by
  have processed := DateTimeCodingProof.processed_header_with_vif raw vib dif vif present readDif readVif
  rw [selected layout _ _ tag] at processed
  have decoded := RecordCalendar.parse layout data header 0#usize raw (recordHeader dif vif layout)
    readRaw processed rfl
  cases header with
  | none => exact PublicRecordConversion.without_header_spec data _ decoded
  | some h => exact PublicRecordConversion.with_header_spec data h _ decoded

theorem simple_record (layout : RecordCalendar.Layout) (data : Slice U8) (header : Option LongTplHeader)
    (difByte vifByte : U8) (payload : List U8) (dif : DataInformation) (vif : value_information.ValueInformation)
    (wire : data.val = difByte :: vifByte :: payload) (short : difByte.val < 128)
    (ordinary : difByte.val % 16 ≠ 15) (shortVif : vifByte.val < 128)
    (readDif : DateTimeCodingProof.decodeDif ⟨⟨difByte⟩, none⟩ = ok (.Ok dif))
    (readVif : DateTimeCodingProof.decodeVif ⟨⟨vifByte⟩, none, none⟩ = ok (.Ok vif))
    (tag : LayoutMatches layout vifByte dif.data_field_coding) :
    publicRecord data header
      ⦃ result => ∃ used, RecordCalendar.outcome layout (simpleHeader difByte vifByte)
        (recordHeader dif vif layout) data.val 2 (result, used) ⦄ := by
  have binary : vifByte ≠ 0x7C#u8 := by
    rintro rfl
    cases layout <;> simp [LayoutMatches] at tag
  exact parse layout data header (simpleHeader difByte vifByte) _ dif vif
    (simple_header_reads data difByte vifByte payload wire short ordinary shortVif binary)
    rfl readDif readVif tag

#print axioms simple_record

#print axioms parse

end PublicCalendar
