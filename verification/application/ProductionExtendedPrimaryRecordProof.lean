import ProductionBcdRecordProof
import ProductionHeaderStdProof
import VifHeadOnIterator
import ProductionDifeLengthProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data
open ProductionVifMetadataPath ProductionMetadataIterator ProductionRecordIterator
open ProductionVifeTransforms
open ProductionSignedRecord (Width)

namespace ProductionExtendedPrimaryRecord

def base (byte : U8) := ProductionPrimaryVif.ordinary (byte.val % 128)

def unitView (units : List value_information.Unit) : List (UnitName × Int) :=
  units.map fun unit => (unit.name, unit.exponent.val)

def selected (byte : U8) (extensions : List U8) : ProductionNonmetricRows.Adjusted :=
  if marker extensions.length false extensions then ProductionNonmetricRows.primary (byte.val % 128) else none

def adjustedExponents (byte : U8) (extensions : List U8) : Int × Int :=
  let adjusted := ProductionVifeRows.foldAdjustments extensions.length false extensions ((base byte).2.2, 0)
  (adjusted.1 + ((selected byte extensions).map Prod.snd).getD 0, adjusted.2)

def expectedUnits (byte : U8) (extensions : List U8) : List (UnitName × Int) :=
  ((selected byte extensions).map Prod.fst).getD (unitView (base byte).2.1)

def Agrees (byte : U8) (extensions : List U8) (value : ValueInformation) : Prop :=
  value.head_labels.val = (base byte).1 ∧
  unitView value.head_units.val = expectedUnits byte extensions ∧
  value.orthogonal.val = extensions ∧
  (value.decimal_scale_exponent.val, value.decimal_offset_exponent.val) = adjustedExponents byte extensions

private theorem primary_coding (byte : U8) (admitted : ProductionPrimaryVif.admits byte) :
    codingOf byte.val = .Primary := by
  have low := admitted.1
  have different : byte.val ≠ 251 := by
    intro same
    rw [same] at low
    omega
  unfold codingOf
  rw [ite_eq_right different]
  split <;> first | rfl | omega

private theorem computed_adjustments (byte : U8) (extensions : Slice U8)
    (bounded : extensions.val.length ≤ 10) (head : VifInfo)
    (row : ProductionPrimaryVif.agrees (byte.val % 128) head)
    (lookup : head_vif_info ⟨byte⟩ extensions.val.head? extensions.val[1]? = ok (.Ok head)) :
    proof_extended_metadata .Primary byte extensions.val.head? ⟨extensions, false⟩ head ⦃ result =>
      match result with
      | .Ok value => Agrees byte extensions.val value
      | .Err _ => False ⦄ := by
  obtain ⟨scale, offset, units, ranFold, ranUnits, boundedTotal⟩ :=
    extended_returns ProductionHeaderStd.split_exact ProductionIteratorStd.nonmetric_option_exact
      ProductionVifHead.head_bounds .Primary byte extensions.val.head? extensions.val[1]?
        ⟨extensions, false⟩ head lookup bounded
  have safe := ProductionVifHead.head_bounds _ _ _ head lookup
  have foldCheck := ProductionVifeRows.bounded_fold_exact ProductionHeaderStd.split_exact extensions
    bounded head.scale head.offset safe.1 safe.2
  have unitCheck := ProductionNonmetricRows.selected_units ProductionIteratorStd.nonmetric_option_exact
    ProductionHeaderStd.split_exact .Primary byte extensions.val.head? extensions
  change proof_vife_fold extensions false (head.scale, head.offset) extensions.len = ok (scale, offset) at ranFold
  rw [ranFold, spec_ok] at foldCheck
  rw [ranUnits, spec_ok] at unitCheck
  change ProductionNonmetricRows.view units = selected byte extensions.val at unitCheck
  have labels := congrArg Prod.fst row.1
  have headUnits := congrArg (fun value => value.2.1) row.1
  have headScale := congrArg (fun value => value.2.2) row.1
  change head.labels.val = (base byte).1 at labels
  change head.units.val = (base byte).2.1 at headUnits
  change head.scale.val = (base byte).2.2 at headScale
  rw [headScale, row.2] at foldCheck
  apply spec_mono (extended_metadata .Primary byte extensions.val.head? ⟨extensions, false⟩ head scale offset
    units ranFold ranUnits boundedTotal)
  intro result checked
  cases result with
  | Err error => cases units <;> contradiction
  | Ok value =>
    cases units with
    | none =>
      change value = assemble head head.units extensions scale offset at checked
      subst value
      have unselected : selected byte extensions.val = none := unitCheck.symm
      simp [Agrees, assemble, labels, expectedUnits, unselected, headUnits, adjustedExponents, ← foldCheck]
    | some units =>
      obtain ⟨alternate, delta⟩ := units
      change value.head_labels = head.labels ∧ value.head_units = alternate ∧ value.orthogonal = extensions ∧
        value.decimal_offset_exponent = offset ∧ value.decimal_scale_exponent.val = scale.val + delta.val at checked
      obtain ⟨decodedLabels, decodedUnits, decodedChain, decodedOffset, decodedScale⟩ := checked
      have chosen : selected byte extensions.val = some (unitView alternate.val, delta.val) := unitCheck.symm
      simp [Agrees, decodedLabels, labels, decodedUnits, decodedChain, expectedUnits, chosen,
        decodedOffset, decodedScale, adjustedExponents, ← foldCheck]

theorem metadata_exact (byte : U8) (extensions : Slice U8)
    (admitted : ProductionPrimaryVif.admits byte)
    (nonempty : extensions.val ≠ []) (bounded : extensions.val.length ≤ 10) :
    convert ⟨⟨byte⟩, some extensions, none⟩ ⦃ result =>
      match result with
      | .Ok value => Agrees byte extensions.val value
      | .Err _ => False ⦄ := by
  have code := primary_coding byte admitted
  have looked := ProductionPrimaryVif.primary_table byte admitted extensions.val.head? extensions.val[1]?
  have clone : ValueInformationFieldExtensions.Insts.CoreCloneClone.clone extensions = ok extensions := by
    simp [ValueInformationFieldExtensions.Insts.CoreCloneClone.clone, core.clone.impls.CloneShared.clone]
  have peek := prefix_exact ProductionIteratorStd.first_exact ProductionIteratorStd.copied_exact (some extensions)
  change proof_vif_prefix (some extensions) = ok (extensions.val.head?, extensions.val[1]?) at peek
  simp only [convert, ValueInformation.Insts.CoreConvertTryFromShared0ValueInformationBlockDataInformationError.try_from,
    coding_exact, code, core.option.Option.Insts.CoreCloneClone.clone, clone, bind_ok, peek,
    core.option.Option.is_some, proof_missing_first, Bool.false_eq_true, ite_false,
    ValueInformationField.Insts.CoreCloneClone.clone, core.clone.impls.CloneU8.clone, lift]
  cases lookup : head_vif_info ⟨byte⟩ extensions.val.head? extensions.val[1]? with
  | div => simp [lookup] at looked
  | vis _ _ => simp [lookup] at looked
  | ret found =>
    rw [lookup, spec_ok] at looked
    cases found with
    | Err error => contradiction
    | Ok head =>
      simp [lookup, core.result.Result.Insts.CoreOpsTry.branch, orthogonal_chain, core.option.Option.unwrap_or,
        core.slice.Slice.is_empty, lift, nonempty]
      exact computed_adjustments byte extensions bounded head looked lookup

def Terminated (extensions : List U8) : Prop :=
  ∃ continuation last, extensions = continuation ++ [last] ∧ continuation.length < 10 ∧
    (∀ byte ∈ continuation, 128 ≤ byte.val) ∧ last.val < 128

theorem correct_span (extensions tail : List U8) (terminated : Terminated extensions) :
    ProductionVifWire.extensionSpan (extensions ++ tail) = .ok extensions := by
  obtain ⟨continuation, last, rfl, bounded, continued, final⟩ := terminated
  let ends : U8 → Bool := fun byte => decide (byte.val < 128)
  have before : continuation.findIdx? ends = none := by
    rw [List.findIdx?_eq_none_iff]
    intro byte member
    simp [ends, Nat.not_lt_of_ge (continued byte member)]
  have find : ProductionVifWire.findTerminator ((continuation ++ [last]) ++ tail) = some continuation.length := by
    unfold ProductionVifWire.findTerminator
    change (((continuation ++ [last]) ++ tail).take 11).findIdx? ends = _
    rw [List.findIdx?_take, List.append_assoc, List.findIdx?_append, before]
    simp [ends, List.findIdx?_cons, final, show continuation.length < 11 by omega]
  unfold ProductionVifWire.extensionSpan
  rw [find]
  simp only [bounded, ite_true]
  have length : (continuation ++ [last]).length = continuation.length + 1 := by simp
  rw [← length]
  exact congrArg Except.ok List.take_left

private theorem raw_header (input : Slice U8) (width : Width) (byte : U8)
    (extensions body : List U8) (wire : input.val = width.dif :: byte :: (extensions ++ body))
    (admitted : ProductionPrimaryVif.admits byte) (high : 128 ≤ byte.val)
    (span : ProductionVifWire.extensionSpan (extensions ++ body) = .ok extensions) :
    ∃ chain, chain.val = extensions ∧
      ProductionConsumption.rawHeader input =
        ok (.Ok (⟨⟨⟨width.dif⟩, none⟩, some ⟨⟨byte⟩, some chain, none⟩⟩ : RawDataRecordHeader)) := by
  let suffix := input.drop 1#usize
  have suffixWire : suffix.val = byte :: (extensions ++ body) := by simp [suffix, wire]
  have binary : byte.val % 128 ≠ 124 := by have h := admitted.1; omega
  have parsed := ProductionVifWire.binary_extensions ProductionIteratorStd.first_exact
    ProductionHeaderStd.vif_scan_exact ProductionHeaderStd.vife_len_exact suffix byte (extensions ++ body)
    suffixWire high binary
  rw [span] at parsed
  cases returned : ProductionVifWire.rawVif suffix with
  | div => simp [returned] at parsed
  | vis _ _ => simp [returned] at parsed
  | ret result =>
    rw [returned, spec_ok] at parsed
    cases result with
    | Err error => contradiction
    | Ok vib =>
      obtain ⟨⟨code⟩, chain, ascii⟩ := vib
      obtain ⟨sameCode, exact, noText⟩ := parsed
      change code = byte at sameCode
      change ascii = none at noText
      subst code
      subst ascii
      cases chain with
      | none => contradiction
      | some chain =>
        have exactChain : chain.val = extensions := Option.some.inj exact
        have noDife : DataInformationField.has_extension ⟨width.dif⟩ = ok false := by
          rw [ProductionDib.flag_correct]
          cases width <;> rfl
        have ordinary : DataInformationField.is_special_function ⟨width.dif⟩ = ok false := by
          have mask : width.dif &&& 15#u8 ≠ 15#u8 := by cases width <;> decide
          simp [DataInformationField.is_special_function, lift, mask]
        have parsedVif :
            ValueInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from (input.drop 1#usize) =
              ok (.Ok ⟨⟨byte⟩, some chain, none⟩) := returned
        refine ⟨chain, exactChain, ?_⟩
        simp [ProductionConsumption.rawHeader, RawDataRecordHeader.Insts.CoreConvertTryFromSharedASliceU8DataRecordError.try_from,
          DataInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from,
          ProductionHeaderStd.split_exact, wire, DataInformationField.Insts.CoreConvertFromU8.from, noDife,
          ordinary, DataInformationBlock.get_size, core.option.Option.as_ref,
          core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, parsedVif,
          core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]

def Reading (width : Width) (byte : U8) (extensions field : List U8) (order : Bool)
    (record : DataRecord) : Prop :=
  record.data.value = some (.Number (ProductionSignedRecord.numberOf order field)) ∧
    record.raw_bytes.val = width.dif :: byte :: (extensions ++ field) ∧
    ∃ metadata, record.data_record_header.processed_data_record_header.value_information = some metadata ∧
      Agrees byte extensions metadata

theorem next_extended (input : Slice U8) (order : Bool) (width : Width) (byte : U8)
    (extensions field tail : List U8)
    (wire : input.val = width.dif :: byte :: (extensions ++ (field ++ tail)))
    (high : 128 ≤ byte.val) (admitted : ProductionPrimaryVif.admits byte)
    (noncalendar : byte.val % 128 ≠ 108 ∧ byte.val % 128 ≠ 109)
    (terminated : Terminated extensions) (fieldSize : field.length = width.size.val) :
    next ⟨0#usize, input, order⟩ ⦃ result =>
      ∃ record after, result = (some (.Ok record), after) ∧ Reading width byte extensions field order record ∧
        after.data = input ∧ after.msb_first = order ∧ after.offset.val = 2 + extensions.length + field.length ∧
        after.data.val.drop after.offset.val = tail ⦄ := by
  obtain ⟨extensionsSlice, chain, header⟩ := raw_header input width byte extensions (field ++ tail) wire
    admitted high (correct_span extensions (field ++ tail) terminated)
  obtain ⟨continuation, last, ending, extBound, _, _⟩ := terminated
  have extNonempty : extensionsSlice.val ≠ [] := by simp [chain, ending]
  have extSize : extensions.length ≤ 10 := by simp [ending]; omega
  have checked := metadata_exact byte extensionsSlice admitted extNonempty (by rw [chain]; exact extSize)
  let vib : ValueInformationBlock := ⟨⟨byte⟩, some extensionsSlice, none⟩
  change convert vib ⦃ _ ⦄ at checked
  obtain ⟨metadata, returned, exactMetadata⟩ : ∃ value, convert vib = ok (.Ok value) ∧ Agrees byte extensions value := by
    cases conversion : convert vib with
    | div => simp [conversion] at checked
    | vis _ _ => simp [conversion] at checked
    | ret result =>
      rw [conversion, spec_ok] at checked
      cases result with
      | Err error => contradiction
      | Ok value => exact ⟨value, rfl, by simpa only [chain] using checked⟩
  let raw : RawDataRecordHeader := ⟨⟨⟨width.dif⟩, none⟩, some vib⟩
  have headerSize : ProductionRawHeader.rawSize raw = 2 + extensions.length := by
    simp [raw, vib, ProductionRawHeader.rawSize, ProductionRawHeader.difSize,
      ProductionRawHeader.vifSize, ProductionRawHeader.extSize, chain]
    omega
  have maxSize : ProductionRawHeader.rawSize raw ≤ Usize.max := by
    rw [headerSize]
    have available : 12 ≤ Usize.max := by scalar_tac
    omega
  have sized := ProductionRawHeader.raw_exact ProductionDifeLength.dife_len_exact
    ProductionIteratorStd.first_exact raw maxSize
  obtain ⟨size, ranSize, sizeExact⟩ : ∃ size, raw.get_size = ok size ∧ size.val = 2 + extensions.length := by
    cases outcome : raw.get_size with
    | div => simp [outcome] at sized
    | vis _ _ => simp [outcome] at sized
    | ret size =>
      rw [outcome, spec_ok] at sized
      exact ⟨size, rfl, sized.1.trans headerSize⟩
  let dif := ProductionSignedRecord.integerDif width
  let processed : ProcessedDataRecordHeader := ⟨some (ProductionProcessedHeader.adjusted vib dif), some metadata⟩
  have coding : (ProductionProcessedHeader.adjusted vib dif).data_field_coding = width.coding := by
    simp [ProductionProcessedHeader.adjusted, vib, ProductVifProof.calendarCoding, noncalendar.1, noncalendar.2]
    cases width <;> rfl
  let state : DataRecords := ⟨0#usize, input, order⟩
  have baseInput : state.data.drop state.offset = input := by apply Slice.ext; simp [state, Slice.drop]
  have inside : state.offset.val < state.data.val.length := by simp [state, wire]
  have ordinary : state.data.val[state.offset.val].val % 16 ≠ 15 := by cases width <;> simp [state, wire, Width.dif]
  have body : (input.drop size).val = field ++ tail := by
    have offset : size.val = extensions.length + 1 + 1 := by omega
    simp [Slice.drop, wire, offset]
  let data : Data := ⟨some (.Number (ProductionSignedRecord.numberOf order field)), width.size⟩
  have decoded := ProductionSignedRecord.decode_integer (input.drop size) width field tail order body fieldSize
  have fits : size.val + width.size.val ≤ (state.data.drop state.offset).val.length := by
    rw [baseInput, wire, sizeExact, ← fieldSize]
    simp only [List.length_cons, List.length_append]
    omega
  let recordBytes : Slice U8 :=
    Slice.from ((state.data.drop state.offset).val.take (size.val + width.size.val)) (by scalar_tac)
  let record : DataRecord := ⟨⟨raw, processed⟩, data, recordBytes⟩
  have step := processed_value_record state inside ordinary raw vib metadata dif size width.size data data
    record (by rw [baseInput]; exact header) rfl returned
    (ProductionDifMetadata.without_extension width.dif) ranSize
    (by simpa [baseInput, coding, data, state] using decoded)
    (ProductionRecordRelabel.nontext _ _ _ (by simp [data])) rfl fits
    (RecordAssembly.assemble_correct _ _ _ _)
  apply spec_mono step
  rintro ⟨item, after⟩ ⟨same, inputBytes, orderExact, cursor, _, _⟩
  change item = some (.Ok record) at same
  change after.data = input at inputBytes
  have exactCursor : after.offset.val = 2 + extensions.length + field.length := by
    simpa [state, sizeExact, fieldSize] using cursor
  refine ⟨record, after, by rw [same], ⟨rfl, ?_, metadata, rfl, exactMetadata⟩,
    inputBytes, orderExact, exactCursor, ?_⟩
  · have count : size.val + width.size.val = extensions.length + field.length + 1 + 1 := by omega
    simp [record, recordBytes, baseInput, wire, count, List.take_append, Nat.add_assoc]
  · rw [inputBytes, exactCursor, wire]
    have count : 2 + extensions.length + field.length = extensions.length + field.length + 1 + 1 := by omega
    rw [count]
    simp [List.drop_append, Nat.add_assoc]

theorem complete_extended (ascii : ProductionVifWire.AsciiLaw) (block : UserDataBlock)
    (input : Slice U8) (order : Bool) (width : Width) (byte : U8) (extensions field tail : List U8)
    (chosen : block.data_records = ok (some ⟨0#usize, input, order⟩))
    (wire : input.val = width.dif :: byte :: (extensions ++ (field ++ tail)))
    (high : 128 ≤ byte.val) (admitted : ProductionPrimaryVif.admits byte)
    (noncalendar : byte.val % 128 ≠ 108 ∧ byte.val % 128 ≠ 109)
    (terminated : Terminated extensions) (fieldSize : field.length = width.size.val) :
    ∃ record rest final, ProductionIteratorRun.Run ⟨0#usize, input, order⟩ (.Ok record :: rest) final ∧
      Reading width byte extensions field order record ∧
      final.data = input ∧ final.msb_first = order ∧ final.offset.val = input.val.length := by
  have afterFirst := next_extended input order width byte extensions field tail wire high admitted
    noncalendar terminated fieldSize
  let post : Item → Usize → Prop := fun item _ =>
    ∃ record, item = .Ok record ∧ Reading width byte extensions field order record
  have initial : next ⟨0#usize, input, order⟩ ⦃ result => ∃ item count,
      StepResult ⟨0#usize, input, order⟩ item count result ∧ post item count ⦄ := by
    apply spec_mono afterFirst
    rintro _ ⟨record, after, rfl, reading, bytes, direction, cursor, _⟩
    have positive : 0 < after.offset.val := by omega
    have bounded : after.offset.val ≤ input.val.length := by
      rw [cursor, wire]
      simp only [List.length_cons, List.length_append]
      omega
    exact ⟨.Ok record, after.offset, ⟨rfl, bytes, direction, by simp, positive, bounded⟩, record, rfl, reading⟩
  obtain ⟨item, _, rest, final, run, ⟨record, rfl, reading⟩, bytes, direction, cursor⟩ :=
    ProductionBcdRecord.complete_from_next ascii block input order post chosen initial
  exact ⟨record, rest, final, run, reading, bytes, direction, cursor⟩

theorem complete_clear_long_extended (ascii : ProductionVifWire.AsciiLaw)
    (link : Option extended_link_layer.ExtendedLinkLayer) (authentication : Option (Slice U8))
    (header : LongTplHeader) (input : Slice U8) (width : Width) (byte : U8) (extensions field tail : List U8)
    (clear : header.is_encrypted = ok false)
    (wire : input.val = width.dif :: byte :: (extensions ++ (field ++ tail)))
    (high : 128 ≤ byte.val) (admitted : ProductionPrimaryVif.admits byte)
    (noncalendar : byte.val % 128 ≠ 108 ∧ byte.val % 128 ≠ 109)
    (terminated : Terminated extensions) (fieldSize : field.length = width.size.val) :
    ∃ record rest final, ProductionIteratorRun.Run ⟨0#usize, input, header.lsb_order⟩ (.Ok record :: rest) final ∧
      Reading width byte extensions field header.lsb_order record ∧
      final.data = input ∧ final.msb_first = header.lsb_order ∧ final.offset.val = input.val.length := by
  apply complete_extended ascii (.VariableDataStructureWithLongTplHeader link authentication header input)
    input header.lsb_order width byte extensions field tail _ wire high admitted noncalendar terminated fieldSize
  rw [selects_records]
  simp [selection, clear]

theorem scale_offset_and_nonmetric_example :
    adjustedExponents 0x90#u8 [0xF7#u8, 0xF9#u8, 0x3D#u8] = (-2, -2) ∧
      expectedUnits 0x90#u8 [0xF7#u8, 0xF9#u8, 0x3D#u8] = [(.AmericanGallon, 1)] := by
  constructor <;> rfl

theorem raw_reading_with_transformed_metadata (input : Slice U8)
    (wire : input.val = [2#u8, 0x90#u8, 0xF7#u8, 0xF9#u8, 0x3D#u8, 0x34#u8, 0x12#u8]) :
    next ⟨0#usize, input, false⟩ ⦃ result =>
      ∃ record metadata value, result.1 = some (.Ok record) ∧ result.2.offset.val = 7 ∧
        record.data.value = some (.Number value) ∧ value.toBits = 0x40b2340000000000 ∧
        record.data_record_header.processed_data_record_header.value_information = some metadata ∧
        metadata.decimal_scale_exponent.val = -2 ∧ metadata.decimal_offset_exponent.val = -2 ∧
        unitView metadata.head_units.val = [(.AmericanGallon, 1)] ⦄ := by
  let chain : List U8 := [0xF7#u8, 0xF9#u8, 0x3D#u8]
  have terminated : Terminated chain := by
    refine ⟨[0xF7#u8, 0xF9#u8], 0x3D#u8, rfl, by decide, ?_, by decide⟩
    intro extension member
    simp at member
    rcases member with rfl | rfl <;> decide
  apply spec_mono (next_extended input false .bits16 0x90#u8 chain [0x34#u8, 0x12#u8] [] wire
    (by decide) (by unfold ProductionPrimaryVif.admits; decide) (by decide) terminated rfl)
  rintro _ ⟨record, after, rfl, ⟨value, _, metadata, found, verified⟩, _, _, cursor, _⟩
  have scale := congrArg Prod.fst (verified.2.2.2.trans scale_offset_and_nonmetric_example.1)
  have offset := congrArg Prod.snd (verified.2.2.2.trans scale_offset_and_nonmetric_example.1)
  exact ⟨record, metadata, _, rfl, cursor, value, by decide, found, scale, offset,
    verified.2.1.trans scale_offset_and_nonmetric_example.2⟩

#print axioms metadata_exact
#print axioms correct_span
#print axioms next_extended
#print axioms complete_extended
#print axioms complete_clear_long_extended
#print axioms raw_reading_with_transformed_metadata

end ProductionExtendedPrimaryRecord
