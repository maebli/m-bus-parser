import ProductionAllExtensionTablesProof
import OmsRowsOnIterator

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data
open ProductionVifMetadataPath ProductionDifeRecord ProductionRecordIterator
open ProductionAllExtensionTables
open ProductionSignedRecord (Width)
open ProductionExtendedPrimaryRecord (unitView)
open ProductionSensorTable (omsRow selectorCode)

namespace ProductionOmsExtensionRecord

def sensorValue (selector : U8) (modifiers : List U8) (value : ValueInformation) : Prop :=
  let row := omsRow (selectorCode (some selector))
  value.head_labels.val = [row.1] ∧
    unitView value.head_units.val = row.2.1 ∧ value.orthogonal.val = modifiers ∧
    (value.decimal_scale_exponent.val, value.decimal_offset_exponent.val) =
      ProductionVifeRows.foldAdjustments modifiers.length false modifiers (row.2.2, 0)

private theorem sensor_head (selector : U8) (modifiers : List U8) :
    head_vif_info ⟨0xFD#u8⟩ (some 0xFD#u8) (selector :: modifiers).head? ⦃ result =>
      match result with
      | .Err _ => False
      | .Ok row =>
        let expected := omsRow (selectorCode (some selector))
        NestedHeadAs [expected.1] expected.2.1 expected.2.2 row ⦄ := by
  rw [main_head_dispatch _ _ _ (by decide)]
  rw [List.head?_cons]
  apply spec_mono (ProductionSensorTable.oms_main 0xFD#u8 (by decide) (some selector))
  intro result checked
  cases result <;> exact checked

private theorem sensor_value (selector : U8) (modifiers : List U8) (value : ValueInformation)
    (verified : TableValue .main 0xFD#u8 (0xFD#u8 :: selector :: modifiers) value) :
    sensorValue selector modifiers value := by
  have checked := nested_value_as 0xFD#u8 (selector :: modifiers) value (sensor_head selector modifiers) verified
  simpa [sensorValue, NestedValueAs, orthogonalBytes, orthogonalDrop, nestedConsumesSelector] using checked

def Reading (diff selector : U8) (dife modifiers field : List U8)
    (order : Bool) (record : DataRecord) : Prop :=
  ReadingWith (sensorValue selector modifiers) diff 0xFD#u8 dife (0xFD#u8 :: selector :: modifiers) field order record

theorem next_sensor (input : Slice U8) (order : Bool) (width : Width) (diff selector : U8)
    (dife modifiers field tail : List U8)
    (wire : input.val = wireBytes diff 0xFD#u8 dife (0xFD#u8 :: selector :: modifiers) (field ++ tail))
    (low : diff.val % 16 = width.dif.val) (difValid : WireChain diff dife)
    (valid : WireChain 0xFD#u8 (0xFD#u8 :: selector :: modifiers)) (fieldSize : field.length = width.size.val) :
    next ⟨0#usize, input, order⟩ ⦃ result =>
      ∃ record after, result = (some (.Ok record), after) ∧ Reading diff selector dife modifiers field order record ∧
        after.data = input ∧ after.msb_first = order ∧
        after.offset.val = 4 + dife.length + modifiers.length + field.length ∧
        after.data.val.drop after.offset.val = tail ⦄ := by
  apply spec_mono (next_table input order width .main diff 0xFD#u8 dife (0xFD#u8 :: selector :: modifiers)
    field tail wire low difValid valid (Or.inl rfl) fieldSize)
  rintro _ ⟨record, after, returned, ⟨reading, raw, numeric, metadata, dif, vif, observed, exact⟩,
    bytes, direction, cursor, suffix⟩
  exact ⟨record, after, returned, ⟨reading, raw, numeric, metadata, dif, vif, observed,
    sensor_value selector modifiers metadata exact⟩, bytes, direction, by simp at cursor; omega, suffix⟩

theorem complete_clear_long_sensor
    (link : Option extended_link_layer.ExtendedLinkLayer) (authentication : Option (Slice U8))
    (header : LongTplHeader) (input : Slice U8) (width : Width) (diff selector : U8)
    (dife modifiers field tail : List U8) (clear : header.is_encrypted = ok false)
    (wire : input.val = wireBytes diff 0xFD#u8 dife (0xFD#u8 :: selector :: modifiers) (field ++ tail))
    (low : diff.val % 16 = width.dif.val) (difValid : WireChain diff dife)
    (valid : WireChain 0xFD#u8 (0xFD#u8 :: selector :: modifiers)) (fieldSize : field.length = width.size.val) :
    ∃ record rest final, ProductionIteratorRun.Run ⟨0#usize, input, header.lsb_order⟩ (.Ok record :: rest) final ∧
      Reading diff selector dife modifiers field header.lsb_order record ∧
      final.data = input ∧ final.msb_first = header.lsb_order ∧ final.offset.val = input.val.length := by
  obtain ⟨record, rest, final, ran, ⟨reading, raw, numeric, metadata, dif, vif, observed, exact⟩, cursor⟩ :=
    complete_clear_long_table ProductionIteratorStd.ascii_exact link authentication header input width .main diff 0xFD#u8 dife
      (0xFD#u8 :: selector :: modifiers) field tail clear wire low difValid valid (Or.inl rfl) fieldSize
  exact ⟨record, rest, final, ran, ⟨reading, raw, numeric, metadata, dif, vif, observed,
    sensor_value selector modifiers metadata exact⟩, cursor⟩

private theorem terminal_chain (selector : U8) (terminal : selector.val < 128) :
    WireChain 0xFD#u8 [0xFD#u8, selector] := by
  unfold WireChain
  rw [ite_eq_left (by decide)]
  refine ⟨[0xFD#u8], selector, rfl, by decide, ?_, terminal⟩
  intro extension member
  simp at member
  subst extension
  decide

theorem next_terminal_sensor (input : Slice U8) (order : Bool) (width : Width) (selector : U8)
    (field tail : List U8)
    (wire : input.val = width.dif :: 0xFD#u8 :: 0xFD#u8 :: selector :: (field ++ tail))
    (terminal : selector.val < 128) (fieldSize : field.length = width.size.val) :
    next ⟨0#usize, input, order⟩ ⦃ result =>
      ∃ record after, result = (some (.Ok record), after) ∧ Reading width.dif selector [] [] field order record ∧
        after.data = input ∧ after.msb_first = order ∧ after.offset.val = 4 + field.length ∧
        after.data.val.drop after.offset.val = tail ⦄ := by
  have low : width.dif.val % 16 = width.dif.val := by cases width <;> decide
  have difValid : WireChain width.dif [] := by cases width <;> simp [WireChain, Width.dif]
  simpa using next_sensor input order width width.dif selector [] [] field tail wire low difValid
    (terminal_chain selector terminal) fieldSize

theorem continued_turbidity (input : Slice U8) (order : Bool) (tail : List U8)
    (wire : input.val = [0x01#u8, 0xFD#u8, 0xFD#u8, 0xA5#u8, 0x77#u8, 0x2A#u8] ++ tail) :
    next ⟨0#usize, input, order⟩ ⦃ result =>
      ∃ record after metadata value, result = (some (.Ok record), after) ∧
        after.offset.val = 6 ∧ after.data.val.drop after.offset.val = tail ∧
        record.data.value = some (.Number value) ∧ value.toBits = 0x4045000000000000 ∧
        record.data_record_header.processed_data_record_header.value_information = some metadata ∧
        metadata.head_labels.val = [.Turbidity] ∧
        unitView metadata.head_units.val = [(.FormazinNephelometricUnit, 1)] ∧
        metadata.orthogonal.val = [0x77#u8] ∧
        metadata.decimal_scale_exponent.val = 1 ∧ metadata.decimal_offset_exponent.val = 0 ⦄ := by
  have valid : WireChain 0xFD#u8 [0xFD#u8, 0xA5#u8, 0x77#u8] := by
    unfold WireChain
    rw [ite_eq_left (by decide)]
    refine ⟨[0xFD#u8, 0xA5#u8], 0x77#u8, rfl, by decide, ?_, by decide⟩
    intro extension member
    simp at member
    rcases member with rfl | rfl <;> decide
  apply spec_mono (next_sensor input order .bits8 1#u8 0xA5#u8 [] [0x77#u8] [0x2A#u8] tail
    wire rfl (by simp [WireChain]) valid rfl)
  rintro _ ⟨record, after, returned, ⟨reading, _, dif, metadata, _, placed, _, labels, units, kept, exponents⟩,
    _, _, cursor, suffix⟩
  have bits : (ProductionSignedRecord.numberOf order [0x2A#u8]).toBits = 0x4045000000000000 := by
    cases order <;> decide
  exact ⟨record, after, metadata, _, returned, cursor, suffix, reading, bits, placed, labels, units, kept,
    congrArg Prod.fst exponents, congrArg Prod.snd exponents⟩

#print axioms next_sensor
#print axioms next_terminal_sensor
#print axioms complete_clear_long_sensor
#print axioms continued_turbidity

end ProductionOmsExtensionRecord
