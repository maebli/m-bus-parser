import RecordHeaderProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_record m_bus_application_layer.data_information
open m_bus_application_layer.variable_user_data RecordParseConsumption PublicRecordHeader

namespace FourDigitBcd

structure VolumeMetadata where
  dif : DataInformation
  vif : value_information.ValueInformation
  readDif : DateTimeCodingProof.decodeDif ⟨⟨0x0A#u8⟩, none⟩ = ok (.Ok dif)
  readVif : DateTimeCodingProof.decodeVif ⟨⟨0x13#u8⟩, none, none⟩ = ok (.Ok vif)
  coding : dif.data_field_coding = .BCD4Digit

theorem header_reads (data : Slice U8) (first second : U8)
    (tail : List U8) (wire : data.val = [0x0A#u8, 0x13#u8, first, second] ++ tail) (metadata : VolumeMetadata) :
    let raw := simpleHeader 0x0A#u8 0x13#u8
    rawHeader data = ok (.Ok raw) ∧
      processedHeader raw = ok (.Ok ⟨some metadata.dif, some metadata.vif⟩) := by
  exact ⟨simple_header_reads data 0x0A#u8 0x13#u8 (first :: second :: tail)
    wire (by decide) (by decide) (by decide) (by decide),
    ordinary_processed_header _ _ metadata.dif metadata.vif rfl metadata.readDif metadata.readVif
      (by decide) (by decide)⟩

theorem step_of_parse (data : Slice U8) (header : Option LongTplHeader) (cursor : Usize)
    (first second : U8) (tail : List U8)
    (wire : data.val.drop cursor.val = [0x0A#u8, 0x13#u8, first, second] ++ tail)
    (post : core.result.Result DataRecord DataRecordError → Prop)
    (checked : DataRecord.parse (data.drop cursor) header 0#usize ⦃ fun (result, used) =>
      post result ∧ used.val = 4 ⦄) :
    next_record data header cursor ⦃ fun (record, next) =>
      (∃ result, record = some result ∧ post result) ∧
      next.val = cursor.val + 4 ∧ data.val.drop next.val = tail ⦄ := by
  have length := congrArg List.length wire
  simp at length
  have within : cursor.val ≤ data.val.length := by omega
  have atRecord : next_record_start data cursor ⦃ result => result = (cursor, none) ⦄ := by
    apply spec_mono (DataField.start_correct data cursor)
    rintro ⟨offset, special⟩ checked
    simp [wire, DataField.firstRecord] at checked
    exact Prod.ext (UScalar.eq_of_val_eq checked.1) checked.2
  unfold next_record
  apply spec_bind atRecord
  rintro _ rfl
  have inside : ¬ data.val.length ≤ cursor.val := by omega
  simp [Slice.len, inside, core.slice.index.SliceIndexRangeFromUsizeSlice.index, within]
  apply spec_bind checked
  rintro ⟨record, used⟩ ⟨agreed, usedSize⟩
  have fits : cursor.val + used.val ≤ Usize.max := by
    have inputBound : data.val.length ≤ Usize.max := by scalar_tac
    omega
  apply spec_bind (Usize.add_spec (x := cursor) (y := used) fits)
  intro next eq
  have advanced : next.val = cursor.val + 4 := by omega
  apply (spec_ok _).2
  refine ⟨⟨record, rfl, agreed⟩, advanced, ?_⟩
  rw [advanced, ← List.drop_drop, wire]
  rfl


end FourDigitBcd
