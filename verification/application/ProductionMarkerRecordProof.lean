import ProductionRecordVifProof
import ProductionFieldExtrasProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_record m_bus_application_layer.data_information
open m_bus_application_layer.variable_user_data
open ProductionVifMetadataPath ProductionRecordIterator ProductionMetadataIterator

namespace ProductionMarkerRecord

def Marker (byte : U8) : Prop := byte = 15#u8 ∨ byte = 31#u8 ∨ byte = 127#u8

def field (input : Slice U8) (byte : U8) : Data :=
  if byte = 127#u8 then ⟨none, 0#usize⟩
  else ⟨some (.ManufacturerSpecific (input.drop 1#usize)), (input.drop 1#usize).len⟩

def raw (byte : U8) : RawDataRecordHeader := ⟨⟨⟨byte⟩, none⟩, none⟩

def info (byte : U8) : ProcessedDataRecordHeader :=
  ⟨some (ProductionDifMetadata.metadata byte (ProductionDifMetadata.baseStorage byte)
    0#u64 0#u64 (ProductionDifMetadata.baseExtension byte) 1#usize), none⟩

theorem header (split : SplitFirstLaw) (input : Slice U8) (byte : U8) (tail : List U8)
    (wire : input.val = byte :: tail) (marker : Marker byte) :
    ProductionConsumption.rawHeader input = ok (.Ok (raw byte)) := by
  rcases marker with rfl | rfl | rfl <;>
    simp [ProductionConsumption.rawHeader, RawDataRecordHeader.Insts.CoreConvertTryFromSharedASliceU8DataRecordError.try_from,
      DataInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from,
      split input, wire, DataInformationField.Insts.CoreConvertFromU8.from,
      DataInformationField.has_extension, DataInformationField.is_special_function,
      DataInformationBlock.get_size, core.option.Option.as_ref, core.result.Result.Insts.CoreOpsTry.branch, lift, raw]

theorem processed (byte : U8) (marker : Marker byte) :
    ProductionConsumption.processedHeader (raw byte) = ok (.Ok (info byte)) := by
  have decoded := ProductionDifMetadata.without_extension byte
  have special : byte.val % 16 = 15 := by rcases marker with rfl | rfl | rfl <;> rfl
  change ProductionProcessedHeader.process (raw byte) = _
  rw [ProductionProcessedHeader.special_without_value (raw byte) rfl special]
  simp [raw, info, decoded]

theorem marker_exact (split : SplitFirstLaw) (input : Slice U8) (byte : U8) (tail : List U8)
    (wire : input.val = byte :: tail) (marker : Marker byte) (order : Bool) :
    DataRecord.parse input order 0#usize ⦃ outcome =>
      ∃ record, outcome = (.Ok record, record.raw_bytes.len) ∧ record.data = field input byte ∧
        record.data_record_header = ⟨raw byte, info byte⟩ ∧
        record.raw_bytes.val = (if byte = 127#u8 then [byte] else input.val) ⦄ := by
  have rawParsed := header split input byte tail wire marker
  have metadata := processed byte marker
  have room : (1#usize).val ≤ input.val.length := by simp [wire]
  have sized : (raw byte).get_size = ok 1#usize := by
    simp [raw, RawDataRecordHeader.get_size, DataInformationBlock.get_size, core.option.Option.as_ref]
  let coding := ProductionDifMetadata.codingOf byte
  have dataDecoded : coding.parse_with_order (input.drop 1#usize) order = ok (.Ok (field input byte)) := by
    rcases marker with rfl | rfl | rfl <;> rfl
  have same : DataRecord.proof_relabel_data (field input byte) (info byte) order = ok (field input byte) := by
    rcases marker with rfl | rfl | rfl <;> rfl
  unfold ProductionConsumption.rawHeader at rawParsed
  unfold ProductionConsumption.processedHeader at metadata
  simp only [DataRecord.parse, rawParsed, bind_ok, metadata, sized, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get, room, ite_true,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, info,
    core.option.Option.as_ref, core.option.Option.map_or,
    DataRecord.parse.closure.Insts.CoreOpsFunctionFnOnceTupleShared1DataInformationDataFieldCoding.call_once]
  change (do
    let datum ← coding.parse_with_order (input.drop 1#usize) order
    _) ⦃ _ ⦄
  simp only [dataDecoded, bind_ok, Data.get_size]
  unfold info at same
  rw [same, bind_ok]
  have bound : (1#usize).val + (field input byte).size.val ≤ Usize.max := by
    have cap := input.property
    rcases marker with rfl | rfl | rfl <;> simp [field, Slice.drop, Slice.from_val, wire] at cap ⊢ <;> omega
  apply spec_bind (Usize.add_spec bound)
  intro total size
  have taken : total.val = (if byte = 127#u8 then 1 else input.val.length) := by
    rcases marker with rfl | rfl | rfl <;> simp [field, Slice.drop, Slice.from_val, wire] at size ⊢ <;> omega
  have fits : total.val ≤ input.val.length := by
    rw [taken]
    split <;> simp [wire]
  simp [core.slice.index.SliceIndexRangeToUsizeSlice.get, core.option.Option.unwrap_or, lift,
    RecordAssembly.assemble_correct, taken, wire]
  split <;> simp_all
  omega

theorem marker_returns (split : SplitFirstLaw) (input : Slice U8) (byte : U8) (tail : List U8)
    (wire : input.val = byte :: tail) (marker : Marker byte) (order : Bool) :
    DataRecord.parse input order 0#usize ⦃ outcome =>
      ∃ record, outcome = (.Ok record, record.raw_bytes.len) ∧ record.data = field input byte ⦄ := by
  apply spec_mono (marker_exact split input byte tail wire marker order)
  rintro outcome ⟨record, returned, value, _, _⟩
  exact ⟨record, returned, value⟩

#print axioms marker_exact
#print axioms marker_returns

end ProductionMarkerRecord
