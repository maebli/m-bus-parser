import RecordDateTimeCoding
import RecordParseConsumptionProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_record m_bus_application_layer.data_information
open m_bus_application_layer.variable_user_data RecordParseConsumption

namespace SpecialDifRecord

inductive Code where
  | manufacturerSpecific
  | moreRecordsFollow
  | globalReadout

def Code.byte : Code → U8
  | .manufacturerSpecific => 0x0F#u8
  | .moreRecordsFollow => 0x1F#u8
  | .globalReadout => 0x7F#u8

def Code.special : Code → SpecialFunctions
  | .manufacturerSpecific => .ManufacturerSpecific
  | .moreRecordsFollow => .MoreRecordsFollow
  | .globalReadout => .GlobalReadoutRequest

def Code.readsRest : Code → Bool
  | .globalReadout => false
  | _ => true

def Code.raw (code : Code) : RawDataRecordHeader :=
  ⟨⟨⟨code.byte⟩, none⟩, none⟩

structure Metadata (code : Code) where
  dif : DataInformation
  readDif : DateTimeCodingProof.decodeDif code.raw.data_information_block = ok (.Ok dif)
  coding : dif.data_field_coding = .SpecialFunctions code.special

private theorem raw_header (code : Code) (data : Slice U8) (tail : List U8) (wire : data.val = code.byte :: tail) :
    rawHeader data = ok (.Ok code.raw) := by
  have checked := raw_correct data
  cases computed : rawHeader data with
  | vis effect continuation => simp [computed] at checked
  | div => simp [computed] at checked
  | ret outcome =>
    rw [computed, spec_ok] at checked
    cases code <;>
      simp_all [rawAgrees, DataField.headerAgrees, Code.byte, Code.raw]

def agrees (code : Code) (metadata : Metadata code) (tail : List U8) :
    core.result.Result DataRecord DataRecordError → Prop
  | .Err _ => False
  | .Ok record =>
    record.data_record_header = ⟨code.raw, ⟨some metadata.dif, none⟩⟩ ∧
      record.raw_bytes.val = code.byte :: (if code.readsRest then tail else []) ∧
      record.data.size.val = (if code.readsRest then tail.length else 0) ∧
      if code.readsRest then
        ∃ payload : Slice U8, record.data.value = some (.ManufacturerSpecific payload) ∧ payload.val = tail
      else record.data.value = none

theorem parse (code : Code) (data : Slice U8) (header : Option LongTplHeader) (prior : Usize)
    (tail : List U8) (wire : data.val = code.byte :: tail) (metadata : Metadata code) :
    DataRecord.parse data header prior ⦃ fun (result, used) =>
      agrees code metadata tail result ∧ used.val = (if code.readsRest then tail.length + 1 else 1) ⦄ := by
  let processed : ProcessedDataRecordHeader := ⟨some metadata.dif, none⟩
  have readRaw := raw_header code data tail wire
  have codeSpecial : code.raw.data_information_block.data_information_field.data.val % 16 = 15 := by
    cases code <;> decide
  have readProcessed : processedHeader code.raw = ok (.Ok processed) :=
    DateTimeCodingProof.processed_header_without_vif _ metadata.dif rfl codeSpecial metadata.readDif
  have size : (1#usize).val = RecordHeaderSize.rawSize code.raw := rfl
  let rest := data.drop 1#usize
  have restBytes : rest.val = tail := by simp [rest, wire]
  let field : Data := if code.readsRest then ⟨some (.ManufacturerSpecific rest), rest.len⟩ else ⟨none, 0#usize⟩
  have readField : (recordCoding processed).parse (data.drop 1#usize) header = ok (.Ok field) := by
    change metadata.dif.data_field_coding.parse rest header = _
    rw [metadata.coding]
    cases code <;> rfl
  have fieldSize : field.size.val = if code.readsRest then tail.length else 0 := by
    cases code <;> simp [field, Code.readsRest, Slice.len, restBytes]
  have inputBound : data.val.length ≤ Usize.max := by scalar_tac
  have addFits : (1#usize).val + field.size.val ≤ Usize.max := by
    simp only [wire, List.length_cons] at inputBound
    rw [fieldSize]
    cases code <;> simp [Code.readsRest] <;> omega
  apply spec_mono (successful_consumption data header prior code.raw processed 1#usize field
    readRaw readProcessed size readField addFits)
  rintro ⟨result, used⟩ ⟨accepted, usedSize⟩
  cases result with
  | Err error => simp [decodedRecord] at accepted
  | Ok record =>
    obtain ⟨recordHeader, recordField, rawBytes⟩ := accepted
    simp only [fieldSize, wire, List.length_cons] at rawBytes usedSize
    cases code <;>
      simp_all [agrees, field, Code.readsRest, processed, Slice.len, Nat.add_comm]

theorem step (code : Code) (data : Slice U8) (header : Option LongTplHeader) (cursor : Usize)
    (tail : List U8) (wire : data.val.drop cursor.val = code.byte :: tail) (metadata : Metadata code) :
    next_record data header cursor ⦃ fun (result, next) =>
      (∃ record, result = some record ∧ agrees code metadata tail record) ∧
      next.val = (if code.readsRest then data.val.length else cursor.val + 1) ∧
      data.val.drop next.val = (if code.readsRest then [] else tail) ⦄ := by
  have length := congrArg List.length wire
  simp only [List.length_drop, List.length_cons] at length
  have within : cursor.val ≤ data.val.length := by omega
  have atRecord : next_record_start data cursor ⦃ result => result = (cursor, some code.special) ⦄ := by
    apply spec_mono (DataField.start_correct data cursor)
    rintro ⟨offset, special⟩ checked
    have selected : DataField.firstRecord cursor.val (code.byte :: tail) = (cursor.val, some code.special) := by
      cases code <;> rfl
    rw [wire, selected] at checked
    obtain ⟨offsetEq, specialEq⟩ := Prod.mk.inj checked
    exact Prod.ext (UScalar.eq_of_val_eq offsetEq) specialEq
  have decoded := parse code (data.drop cursor) header 0#usize tail (by simpa using wire) metadata
  have inside : ¬ data.val.length ≤ cursor.val := by omega
  unfold next_record
  apply spec_bind atRecord
  rintro _ rfl
  simp [Slice.len, inside, core.slice.index.SliceIndexRangeFromUsizeSlice.index, within]
  cases code <;> simp only [Code.special]
  case manufacturerSpecific | moreRecordsFollow =>
    apply spec_bind decoded
    rintro ⟨result, used⟩ ⟨agreed, _⟩
    exact (spec_ok _).2 ⟨⟨result, rfl, agreed⟩, rfl, List.drop_length⟩
  case globalReadout =>
    have inputBound : data.val.length ≤ Usize.max := by scalar_tac
    have addFits : cursor.val + (1#usize).val ≤ Usize.max := by scalar_tac
    apply spec_bind (Usize.add_spec (x := cursor) (y := 1#usize) addFits)
    intro next advanced
    apply spec_bind decoded
    rintro ⟨result, used⟩ ⟨agreed, _⟩
    apply (spec_ok _).2
    exact ⟨⟨result, rfl, agreed⟩, advanced, by rw [advanced, ← List.drop_drop, wire]; rfl⟩

#print axioms parse
#print axioms step

end SpecialDifRecord
