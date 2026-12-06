import ProductionAllExtensionTablesProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data
open ProductionVifMetadataPath ProductionVifeTransforms ProductionDifeRecord
open ProductionMetadataIterator ProductionRecordIterator
open ProductionExtensionTableRecord (Family)
open ProductionSignedRecord (Width)
open ProductionExtendedPrimaryRecord (unitView)

namespace ProductionAllExtensionTables

def nestedLabels (raw : Option U8) : List ValueLabel :=
  match raw.map (fun byte => byte.val % 128) with
  | some 0 => [.CurrentlySelectedApplication]
  | some 2 | some 3 => [.RemainingBatteryLifeTime]
  | some 62 => [.MoistureLevel]
  | _ => [.Reserved]

def nestedUnits (raw : Option U8) : List (UnitName × Int) :=
  match raw.map (fun byte => byte.val % 128) with
  | some 2 => [(.Month, 1)]
  | some 3 => [(.Year, 1)]
  | some 62 => [(.Percent, 1)]
  | _ => []

def NestedHead (second : Option U8) (row : VifInfo) : Prop :=
  NestedHeadAs (nestedLabels second) (nestedUnits second) 0 row

private theorem mask_literal (bits : BitVec 8) : (⟨bits⟩ : U8) &&& 127#u8 = ⟨bits &&& 127#8⟩ := rfl

set_option maxHeartbeats 0 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem nested_head (first : U8) (second : Option U8) (nested : first.val % 128 = 125) :
    head_vif_info ⟨0xFD#u8⟩ (some first) second ⦃ result =>
      match result with
      | .Err _ => False
      | .Ok row => NestedHead second row ⦄ := by
  have masked : first &&& 127#u8 = 125#u8 := by
    apply UScalar.eq_of_val_eq
    change first.val &&& (2 ^ 7 - 1) = 125
    rw [Nat.and_two_pow_sub_one_eq_mod, nested]
  rw [main_head_dispatch _ _ _ (by decide)]
  change first &&& 127#u8 = (⟨125#8⟩ : U8) at masked
  simp +decide [proof_main_head, proof_main_head_3, lift, bind_ok, masked, UScalar.lt_equiv,
    ProductionVifHead.masked_second]
  try unfold nested_main_vife_info
  try simp only [ProductionVifHead.masked_second, bind_ok]
  cases second with
  | none => simp [NestedHead, NestedHeadAs, nestedLabels, nestedUnits, VifInfo.EMPTY, unitView, Array.val_to_slice, Std.Array.empty, lift, bind_ok, spec_ok]
  | some byte =>
    obtain ⟨⟨raw⟩⟩ := byte
    change Fin 256 at raw
    fin_cases raw
    all_goals
      simp +decide [mask_literal, NestedHead, NestedHeadAs, nestedLabels, nestedUnits, VifInfo.EMPTY, unitView,
        Array.make, Array.from, Array.val_to_slice, lift, bind_ok, spec_ok]
    all_goals first | exact ⟨rfl, rfl⟩ | rfl

abbrev NestedValue (first : U8) (incoming : List U8) :=
  NestedValueAs (nestedLabels incoming.head?) (nestedUnits incoming.head?) 0 first incoming

theorem next_nested (input : Slice U8) (order : Bool) (width : Width) (diff first : U8)
    (dife modifiers field tail : List U8)
    (wire : input.val = wireBytes diff 0xFD#u8 dife (first :: modifiers) (field ++ tail))
    (low : diff.val % 16 = width.dif.val) (difValid : WireChain diff dife)
    (valid : WireChain 0xFD#u8 (first :: modifiers)) (nested : first.val % 128 = 125)
    (fieldSize : field.length = width.size.val) :
    next ⟨0#usize, input, order⟩ ⦃ result =>
      ∃ record after, result = (some (.Ok record), after) ∧
        ReadingWith (NestedValue first modifiers) diff 0xFD#u8 dife (first :: modifiers) field order record ∧
        after.data = input ∧ after.msb_first = order ∧
        after.offset.val = 2 + dife.length + (first :: modifiers).length + field.length ∧
        after.data.val.drop after.offset.val = tail ⦄ :=
  next_nested_as input order width diff first dife modifiers field tail wire low difValid valid fieldSize
    (nested_head first modifiers.head? nested)

theorem continued_nested_example (input : Slice U8)
    (wire : input.val = [0x01#u8, 0xFD#u8, 0xFD#u8, 0xBE#u8, 0x77#u8, 0xFF#u8]) :
    next ⟨0#usize, input, false⟩ ⦃ result =>
      ∃ record metadata value, result.1 = some (.Ok record) ∧ result.2.offset.val = 6 ∧
        record.data.value = some (.Number value) ∧ value.toBits = 0xbff0000000000000 ∧
        record.data_record_header.processed_data_record_header.value_information = some metadata ∧
        metadata.head_labels.val = [.MoistureLevel] ∧ unitView metadata.head_units.val = [(.Percent, 1)] ∧
        metadata.orthogonal.val =
          (if nestedConsumesSelector then [0x77#u8] else [0xBE#u8, 0x77#u8]) ∧
        metadata.decimal_scale_exponent.val = 1 ∧ metadata.decimal_offset_exponent.val = 0 ⦄ := by
  let modifiers : List U8 := [0xBE#u8, 0x77#u8]
  have valid : WireChain 0xFD#u8 (0xFD#u8 :: modifiers) := by
    unfold WireChain
    rw [ite_eq_left (by decide)]
    refine ⟨[0xFD#u8, 0xBE#u8], 0x77#u8, rfl, by decide, ?_, by decide⟩
    intro extension member
    simp at member
    rcases member with rfl | rfl <;> decide
  apply spec_mono (next_nested input false .bits8 1#u8 0xFD#u8 [] modifiers [0xFF#u8] [] wire rfl
    (by simp [WireChain]) valid (by decide) rfl)
  rintro _ ⟨record, after, rfl, ⟨reading, _, dif, metadata, _, placed, _, labels, units, retained, exponents⟩, _, _, cursor, _⟩
  have kept : metadata.orthogonal.val =
      (if nestedConsumesSelector then [0x77#u8] else [0xBE#u8, 0x77#u8]) := by
    cases consumes : nestedConsumesSelector <;>
      simpa [orthogonalBytes, orthogonalDrop, modifiers, consumes] using retained
  exact ⟨record, metadata, _, rfl, cursor, reading, by decide, placed, labels, units, kept,
    congrArg Prod.fst exponents, congrArg Prod.snd exponents⟩

#print axioms nested_head
#print axioms next_nested
#print axioms continued_nested_example

end ProductionAllExtensionTables
