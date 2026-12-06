import ProductionExtendedPrimaryRecordProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data
open ProductionMetadataIterator ProductionRecordIterator
open ProductionSignedRecord (Width)
open ProductionExtendedPrimaryRecord (Terminated Agrees)

namespace ProductionDifeRecord

def WireChain (byte : U8) (extensions : List U8) : Prop :=
  if 128 ≤ byte.val then Terminated extensions else extensions = []

def chainBytes (extensions : Option (Slice U8)) : List U8 :=
  (extensions.map (·.val)).getD []

theorem chain_bound (byte : U8) (extensions : List U8) (wire : WireChain byte extensions) :
    extensions.length ≤ 10 := by
  unfold WireChain at wire
  split at wire
  · obtain ⟨before, last, rfl, bounded, _, _⟩ := wire
    simp
    omega
  · simp [wire]

private theorem continued_count (extensions tail : List U8) (terminated : Terminated extensions) :
    ((extensions ++ tail).takeWhile ProductionDib.continued).length + 1 = extensions.length := by
  obtain ⟨before, last, rfl, _, more, final⟩ := terminated
  have accepts : ∀ byte ∈ before, ProductionDib.continued byte = true := by
    intro byte member
    simp [ProductionDib.continued, more byte member]
  have stops : ProductionDib.continued last = false := by
    simp [ProductionDib.continued, Nat.not_le_of_lt final]
  rw [List.append_assoc, List.takeWhile_append_of_pos accepts]
  simp [stops]

private theorem dib_exact (input : Slice U8) (byte : U8) (extensions tail : List U8)
    (wire : input.val = byte :: (extensions ++ tail)) (valid : WireChain byte extensions) :
    ∃ dib, ProductionDib.parse input = ok (.Ok dib) ∧ dib.data_information_field.data = byte ∧
      chainBytes dib.data_information_field_extension = extensions := by
  have checked := ProductionDib.header_correct input
    ((ProductionIteratorStd.dife_split_exact ProductionHeaderStd.split_exact) input)
    ProductionHeaderStd.dife_count_exact
  by_cases continued : 128 ≤ byte.val
  · have terminates : Terminated extensions := by simpa [WireChain, continued] using valid
    have count := continued_count extensions tail terminates
    have bounded : ¬ 10 < extensions.length := Nat.not_lt_of_ge (chain_bound byte extensions valid)
    have enough : ¬ (extensions ++ tail).length < extensions.length := by simp
    have flag : ProductionDib.continued byte = true := by simp [ProductionDib.continued, continued]
    rw [wire] at checked
    cases result : ProductionDib.parse input with
    | div => simp [result] at checked
    | vis _ _ => simp [result] at checked
    | ret output =>
      rw [result, spec_ok] at checked
      simp only [ProductionDib.headerAgrees, flag, Bool.not_true, Bool.false_eq_true, ite_false, count, bounded, enough] at checked
      cases output with
      | Err error => contradiction
      | Ok dib =>
        rcases dib with ⟨head, none | actual⟩
        · contradiction
        · exact ⟨⟨head, some actual⟩, rfl, checked.1, checked.2.trans List.take_left⟩
  · have absent : extensions = [] := by simpa [WireChain, continued] using valid
    have flag : ProductionDib.continued byte = false := by simp [ProductionDib.continued, continued]
    rw [wire] at checked
    cases result : ProductionDib.parse input with
    | div => simp [result] at checked
    | vis _ _ => simp [result] at checked
    | ret output =>
      rw [result, spec_ok] at checked
      simp only [ProductionDib.headerAgrees, flag, Bool.not_false, ite_true] at checked
      subst output
      exact ⟨_, rfl, rfl, absent.symm⟩

private theorem vib_exact (input : Slice U8) (byte : U8) (extensions tail : List U8)
    (wire : input.val = byte :: (extensions ++ tail)) (valid : WireChain byte extensions)
    (binary : byte.val % 128 ≠ 124) :
    ∃ vib, ProductionVifWire.rawVif input = ok (.Ok vib) ∧ vib.value_information.data = byte ∧
      chainBytes vib.value_information_extension = extensions ∧
      (∀ actual, vib.value_information_extension = some actual → actual.val ≠ []) ∧
      vib.plaintext_vife = none := by
  by_cases continued : 128 ≤ byte.val
  · have terminates : Terminated extensions := by simpa [WireChain, continued] using valid
    have parsed := ProductionVifWire.binary_extensions ProductionIteratorStd.first_exact
      ProductionHeaderStd.vif_scan_exact ProductionHeaderStd.vife_len_exact input byte (extensions ++ tail)
      wire continued binary
    rw [ProductionExtendedPrimaryRecord.correct_span extensions tail terminates] at parsed
    cases returned : ProductionVifWire.rawVif input with
    | div => simp [returned] at parsed
    | vis _ _ => simp [returned] at parsed
    | ret result =>
      rw [returned, spec_ok] at parsed
      cases result with
      | Err error => contradiction
      | Ok vib =>
        rcases vib with ⟨head, none | actual, plaintext⟩
        · exact False.elim (by simpa using parsed.2.1)
        · have bytes : actual.val = extensions := Option.some.inj parsed.2.1
          refine ⟨⟨head, some actual, plaintext⟩, rfl, parsed.1, bytes, ?_, parsed.2.2⟩
          intro ext equal
          cases equal
          obtain ⟨before, last, ending, _, _, _⟩ := terminates
          simp [bytes, ending]
  · have empty : extensions = [] := by simpa [WireChain, continued] using valid
    exact ⟨⟨⟨byte⟩, none, none⟩,
      ProductionVifWire.single_byte_block ProductionIteratorStd.first_exact input byte (extensions ++ tail)
        wire (by omega) binary, rfl, empty.symm, by simp, rfl⟩

def initialDif (byte : U8) : ProductionDifeScan.PackedFields :=
  ProductionDifeScan.fields (ProductionDifMetadata.baseStorage byte) 0#u64 0#u64
    (ProductionDifMetadata.baseExtension byte) 1#usize

def modeledDif (byte : U8) (extensions : List U8) :=
  ProductionDifMetadata.withDif byte (ProductionDifeScan.scan extensions 0 (initialDif byte))

private theorem packed_returns (extensions : List U8) (position : Nat) (start : ProductionDifeScan.PackedFields)
    (bounded : position + extensions.length ≤ 10) :
    ∃ packed, ProductionDifeScan.scan extensions position start = .Ok packed := by
  induction extensions generalizing position start with
  | nil => exact ⟨start, rfl⟩
  | cons byte tail ih =>
    simp only [List.length_cons] at bounded
    simp only [ProductionDifeScan.scan, show ¬ 10 ≤ position by omega, ite_false]
    exact ih _ _ (by omega)

theorem dif_metadata (dib : DataInformationBlock) (byte : U8) (extensions : List U8)
    (head : dib.data_information_field.data = byte)
    (chain : chainBytes dib.data_information_field_extension = extensions) (bounded : extensions.length ≤ 10) :
    ∃ metadata, ProductionDifMetadata.convert dib = ok (.Ok metadata) ∧
      ProductionDifMetadata.observeRecord (.Ok metadata) = modeledDif byte extensions ∧
      metadata.data_field_coding = ProductionDifMetadata.codingOf byte := by
  have checked := ProductionDifMetadata.decoded
    (ProductionIteratorStd.dife_split_exact ProductionHeaderStd.split_exact) ProductionIteratorStd.dife_empty_exact dib
  obtain ⟨packed, packedExact⟩ := packed_returns extensions 0 (initialDif byte) (by simpa)
  change (dib.data_information_field_extension.map (·.val)).getD [] = extensions at chain
  simp only [head, chain] at checked
  change ProductionDifMetadata.convert dib ⦃ result =>
    ProductionDifMetadata.observeRecord result = modeledDif byte extensions ⦄ at checked
  have model : modeledDif byte extensions = .Ok (packed, ProductionDifMetadata.functionOf byte, ProductionDifMetadata.codingOf byte) := by
    simp [modeledDif, ProductionDifMetadata.withDif, packedExact]
  cases result : ProductionDifMetadata.convert dib with
  | div => simp [result] at checked
  | vis _ _ => simp [result] at checked
  | ret outcome =>
    rw [result, spec_ok] at checked
    cases outcome with
    | Err error => simp [ProductionDifMetadata.observeRecord, model] at checked
    | Ok metadata =>
      refine ⟨metadata, rfl, checked, ?_⟩
      rw [model] at checked
      exact congrArg (fun reading : ProductionDifMetadata.Reading => reading.2.2)
        (core.result.Result.Ok.inj checked)

private theorem primary_metadata (vib : ValueInformationBlock) (byte : U8) (extensions : List U8)
    (head : vib.value_information.data = byte) (chain : chainBytes vib.value_information_extension = extensions)
    (nonempty : ∀ actual, vib.value_information_extension = some actual → actual.val ≠ [])
    (noText : vib.plaintext_vife = none) (bounded : extensions.length ≤ 10)
    (admitted : ProductionPrimaryVif.admits byte) :
    ∃ metadata, ProductionProcessedHeader.values vib = ok (.Ok metadata) ∧ Agrees byte extensions metadata := by
  rcases vib with ⟨⟨code⟩, none | actual, plaintext⟩ <;>
    (change code = byte at head; change plaintext = none at noText; subst code; subst plaintext)
  · change [] = extensions at chain
    subst extensions
    have checked := ProductionPrimaryVif.without_extensions byte admitted
    change ProductionProcessedHeader.values (ProductionSignedRecord.primaryVib byte) ⦃ _ ⦄ at checked
    cases result : ProductionProcessedHeader.values (ProductionSignedRecord.primaryVib byte) with
    | div => simp [result] at checked
    | vis _ _ => simp [result] at checked
    | ret output =>
      rw [result, spec_ok] at checked
      cases output with
      | Err error => contradiction
      | Ok metadata =>
        obtain ⟨baseMatches, baseline, plain⟩ := checked
        have labels := congrArg Prod.fst baseMatches
        have units := congrArg (fun a => a.2.1) baseMatches
        have scale := congrArg (fun a => a.2.2) baseMatches
        exact ⟨metadata, result, by
          simpa [Agrees, ProductionExtendedPrimaryRecord.expectedUnits, ProductionExtendedPrimaryRecord.selected,
            ProductionExtendedPrimaryRecord.adjustedExponents, ProductionExtendedPrimaryRecord.base,
            ProductionVifeTransforms.marker, ProductionVifeRows.foldAdjustments] using
              And.intro labels (And.intro (congrArg ProductionExtendedPrimaryRecord.unitView units)
                (And.intro plain (And.intro scale baseline)))⟩
  · change actual.val = extensions at chain
    subst extensions
    have checked := ProductionExtendedPrimaryRecord.metadata_exact byte actual admitted (nonempty actual rfl) bounded
    change ProductionProcessedHeader.values ⟨⟨byte⟩, some actual, none⟩ ⦃ _ ⦄ at checked
    cases result : ProductionProcessedHeader.values ⟨⟨byte⟩, some actual, none⟩ with
    | div => simp [result] at checked
    | vis _ _ => simp [result] at checked
    | ret output =>
      rw [result, spec_ok] at checked
      cases output with
      | Err error => contradiction
      | Ok metadata => exact ⟨metadata, rfl, checked⟩

def wireBytes (diff vif : U8) (dife vife body : List U8) : List U8 :=
  diff :: (dife ++ vif :: (vife ++ body))

private theorem ext_size (extensions : Option (Slice U8)) :
    ProductionRawHeader.extSize extensions = (chainBytes extensions).length := by
  cases extensions <;> rfl

private theorem raw_both (input : Slice U8) (diff vif : U8) (dife vife body : List U8)
    (wire : input.val = wireBytes diff vif dife vife body)
    (difValid : WireChain diff dife) (vifValid : WireChain vif vife)
    (ordinary : diff.val % 16 ≠ 15) (binary : vif.val % 128 ≠ 124) :
    ∃ dib vib, ProductionConsumption.rawHeader input = ok (.Ok ⟨dib, some vib⟩) ∧
      dib.data_information_field.data = diff ∧ chainBytes dib.data_information_field_extension = dife ∧
      vib.value_information.data = vif ∧ chainBytes vib.value_information_extension = vife ∧
      (∀ actual, vib.value_information_extension = some actual → actual.val ≠ []) ∧ vib.plaintext_vife = none := by
  obtain ⟨dib, decodedDif, difHead, difExact⟩ := dib_exact input diff dife (vif :: (vife ++ body)) wire difValid
  have bound := chain_bound diff dife difValid
  have rawSize : ProductionRawHeader.difSize dib = 1 + dife.length := by
    rw [ProductionRawHeader.difSize, ext_size, difExact]
  have safe : ProductionRawHeader.difSize dib ≤ Usize.max := by
    rw [rawSize]
    have enough : 11 ≤ Usize.max := by scalar_tac
    omega
  have checked := ProductionRawHeader.dif_size_exact ProductionDifeLength.dife_len_exact dib safe
  obtain ⟨size, ranSize, sizeExact⟩ : ∃ size, dib.get_size = ok size ∧ size.val = 1 + dife.length := by
    cases result : dib.get_size with
    | div => simp [result] at checked
    | vis _ _ => simp [result] at checked
    | ret size =>
      rw [result, spec_ok] at checked
      exact ⟨size, rfl, checked.trans rawSize⟩
  have suffixWire : (input.drop size).val = vif :: (vife ++ body) := by
    have cursor : size.val = dife.length + 1 := by omega
    simp [Slice.drop, wire, wireBytes, cursor]
  obtain ⟨vib, decodedVif, vifHead, vifExact, nonempty, noText⟩ :=
    vib_exact (input.drop size) vif vife body suffixWire vifValid binary
  refine ⟨dib, vib, ?_, difHead, difExact, vifHead, vifExact, nonempty, noText⟩
  have notSpecial : dib.data_information_field.is_special_function = ok false := by
    have mask : diff &&& 15#u8 ≠ 15#u8 := by
      intro same
      apply ordinary
      have values := congrArg UScalar.val same
      change diff.val &&& (2 ^ 4 - 1) = 15 at values
      rwa [Nat.and_two_pow_sub_one_eq_mod] at values
    cases hidden : dib.data_information_field with
    | mk byte =>
      rw [hidden] at difHead
      change byte = diff at difHead
      simp [DataInformationField.is_special_function, difHead, lift, mask]
  have fits : size.val ≤ input.val.length := by
    rw [wire, sizeExact]
    simp only [wireBytes, List.length_cons, List.length_append]
    omega
  have readDif : DataInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from input =
      ok (.Ok dib) := decodedDif
  have readVif : ValueInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from
      (input.drop size) = ok (.Ok vib) := decodedVif
  simp [ProductionConsumption.rawHeader,
    RawDataRecordHeader.Insts.CoreConvertTryFromSharedASliceU8DataRecordError.try_from,
    readDif, ranSize, notSpecial, core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    fits, readVif, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]

def ReadingWith (valuePost : ValueInformation → Prop)
    (diff vif : U8) (dife vife field : List U8) (order : Bool) (record : DataRecord) : Prop :=
  record.data.value = some (.Number (ProductionSignedRecord.numberOf order field)) ∧
    record.raw_bytes.val = wireBytes diff vif dife vife field ∧
    ∃ numeric units,
      record.data_record_header.processed_data_record_header.data_information = some numeric ∧
      record.data_record_header.processed_data_record_header.value_information = some units ∧
      ProductionDifMetadata.observeRecord (.Ok numeric) = modeledDif diff dife ∧ valuePost units

def Reading (diff vif : U8) (dife vife field : List U8) (order : Bool) (record : DataRecord) : Prop :=
  ReadingWith (Agrees vif vife) diff vif dife vife field order record

theorem next_with_value_metadata (input : Slice U8) (order : Bool) (width : Width) (diff vif : U8)
    (dife vife field tail : List U8)
    (wire : input.val = wireBytes diff vif dife vife (field ++ tail))
    (low : diff.val % 16 = width.dif.val) (difValid : WireChain diff dife) (vifValid : WireChain vif vife)
    (binary : vif.val % 128 ≠ 124) (noncalendar : vif.val % 128 ≠ 108 ∧ vif.val % 128 ≠ 109)
    (valuePost : ValueInformation → Prop)
    (decodeValue : ∀ block : ValueInformationBlock, block.value_information.data = vif →
      chainBytes block.value_information_extension = vife →
      (∀ actual, block.value_information_extension = some actual → actual.val ≠ []) →
      block.plaintext_vife = none → vife.length ≤ 10 →
      ∃ value, ProductionProcessedHeader.values block = ok (.Ok value) ∧ valuePost value)
    (fieldSize : field.length = width.size.val) :
    next ⟨0#usize, input, order⟩ ⦃ result =>
      ∃ record after, result = (some (.Ok record), after) ∧ ReadingWith valuePost diff vif dife vife field order record ∧
        after.data = input ∧ after.msb_first = order ∧
        after.offset.val = 2 + dife.length + vife.length + field.length ∧
        after.data.val.drop after.offset.val = tail ⦄ := by
  have regular : diff.val % 16 ≠ 15 := by rw [low]; cases width <;> decide
  obtain ⟨dib, vib, rawParsed, difHead, difExact, vifHead, vifExact, vifNonempty, noText⟩ :=
    raw_both input diff vif dife vife (field ++ tail) wire difValid vifValid regular binary
  have difBound := chain_bound diff dife difValid
  have vifBound := chain_bound vif vife vifValid
  obtain ⟨dif, difParsed, difMetadata, difCoding⟩ := dif_metadata dib diff dife difHead difExact difBound
  obtain ⟨value, vifParsed, vifMetadata⟩ := decodeValue vib vifHead vifExact vifNonempty noText vifBound
  let raw : RawDataRecordHeader := ⟨dib, some vib⟩
  have headerSize : ProductionRawHeader.rawSize raw = 2 + dife.length + vife.length := by
    simp [raw, ProductionRawHeader.rawSize, ProductionRawHeader.difSize, ProductionRawHeader.vifSize,
      noText, ext_size, difExact, vifExact]
    omega
  have bounded : ProductionRawHeader.rawSize raw ≤ Usize.max := by
    rw [headerSize]
    have available : 22 ≤ Usize.max := by scalar_tac
    omega
  have checked := ProductionRawHeader.raw_exact ProductionDifeLength.dife_len_exact
    ProductionIteratorStd.first_exact raw bounded
  obtain ⟨size, ranSize, sizeExact⟩ : ∃ size, raw.get_size = ok size ∧ size.val = 2 + dife.length + vife.length := by
    cases result : raw.get_size with
    | div => simp [result] at checked
    | vis _ _ => simp [result] at checked
    | ret size =>
      rw [result, spec_ok] at checked
      exact ⟨size, rfl, checked.1.trans headerSize⟩
  have coding : dif.data_field_coding = width.coding := by
    rw [difCoding, ProductionDifMetadata.codingOf, low]
    cases width <;> rfl
  have adjustedSame : ProductionProcessedHeader.adjusted vib dif = dif := by
    unfold ProductionProcessedHeader.adjusted
    rw [vifHead]
    simp [ProductVifProof.calendarCoding, noncalendar.1, noncalendar.2]
  let state : DataRecords := ⟨0#usize, input, order⟩
  have baseInput : state.data.drop state.offset = input := by apply Slice.ext; simp [state, Slice.drop]
  have inside : state.offset.val < state.data.val.length := by simp [state, wire, wireBytes]
  have ordinary : state.data.val[state.offset.val].val % 16 ≠ 15 := by simpa [state, wire, wireBytes] using regular
  have body : (input.drop size).val = field ++ tail := by
    have offset : size.val = dife.length + (vife.length + 1) + 1 := by omega
    simp [Slice.drop, wire, wireBytes, offset, List.drop_append]
  have decoded := ProductionSignedRecord.decode_integer (input.drop size) width field tail order body fieldSize
  let data : Data := ⟨some (.Number (ProductionSignedRecord.numberOf order field)), width.size⟩
  have fits : size.val + width.size.val ≤ (state.data.drop state.offset).val.length := by
    rw [baseInput, wire, sizeExact, ← fieldSize]
    simp only [wireBytes, List.length_cons, List.length_append]
    omega
  let recordBytes : Slice U8 :=
    Slice.from ((state.data.drop state.offset).val.take (size.val + width.size.val)) (by scalar_tac)
  let record : DataRecord :=
    ⟨⟨raw, ⟨some (ProductionProcessedHeader.adjusted vib dif), some value⟩⟩, data, recordBytes⟩
  have stepped := processed_value_record state inside ordinary raw vib value dif size width.size data data
    record (by rw [baseInput]; exact rawParsed) rfl vifParsed difParsed ranSize
    (by simpa [baseInput, adjustedSame, coding, data, state] using decoded)
    (ProductionRecordRelabel.nontext _ _ _ (by simp [data])) rfl fits
    (RecordAssembly.assemble_correct _ _ _ _)
  apply spec_mono stepped
  rintro ⟨item, after⟩ ⟨same, inputBytes, orderExact, cursor, _, _⟩
  change item = some (.Ok record) at same
  change after.data = input at inputBytes
  have exactCursor : after.offset.val = 2 + dife.length + vife.length + field.length := by
    simpa [state, sizeExact, fieldSize] using cursor
  refine ⟨record, after, by rw [same], ⟨rfl, ?_, dif, value, ?_, rfl, difMetadata, vifMetadata⟩,
    inputBytes, orderExact, exactCursor, ?_⟩
  · have full : input.val = wireBytes diff vif dife vife field ++ tail := by
      simpa only [wireBytes, List.append_assoc, List.cons_append] using wire
    have count : size.val + width.size.val = (wireBytes diff vif dife vife field).length := by
      simp only [wireBytes, List.length_cons, List.length_append]
      omega
    simp only [record, recordBytes, Slice.from_val, baseInput, full, count, List.take_left]
  · simp [record, adjustedSame]
  · have full : input.val = wireBytes diff vif dife vife field ++ tail := by
      simpa only [wireBytes, List.append_assoc, List.cons_append] using wire
    have count : 2 + dife.length + vife.length + field.length = (wireBytes diff vif dife vife field).length := by
      simp only [wireBytes, List.length_cons, List.length_append]
      omega
    rw [inputBytes, exactCursor, full, count]
    simp

theorem next_dife (input : Slice U8) (order : Bool) (width : Width) (diff vif : U8)
    (dife vife field tail : List U8)
    (wire : input.val = wireBytes diff vif dife vife (field ++ tail))
    (low : diff.val % 16 = width.dif.val) (difValid : WireChain diff dife) (vifValid : WireChain vif vife)
    (primary : ProductionPrimaryVif.admits vif) (noncalendar : vif.val % 128 ≠ 108 ∧ vif.val % 128 ≠ 109)
    (fieldSize : field.length = width.size.val) :
    next ⟨0#usize, input, order⟩ ⦃ result =>
      ∃ record after, result = (some (.Ok record), after) ∧ Reading diff vif dife vife field order record ∧
        after.data = input ∧ after.msb_first = order ∧
        after.offset.val = 2 + dife.length + vife.length + field.length ∧
        after.data.val.drop after.offset.val = tail ⦄ :=
  next_with_value_metadata input order width diff vif dife vife field tail wire low difValid vifValid
    (by have bound := primary.1; omega) noncalendar (Agrees vif vife)
    (fun vib head chain nonempty noText bound => primary_metadata vib vif vife head chain nonempty noText bound primary)
    fieldSize

theorem complete_with_value_metadata (ascii : ProductionVifWire.AsciiLaw) (block : UserDataBlock)
    (input : Slice U8) (order : Bool) (width : Width) (diff vif : U8) (dife vife field tail : List U8)
    (chosen : block.data_records = ok (some ⟨0#usize, input, order⟩))
    (wire : input.val = wireBytes diff vif dife vife (field ++ tail))
    (low : diff.val % 16 = width.dif.val) (difValid : WireChain diff dife) (vifValid : WireChain vif vife)
    (binary : vif.val % 128 ≠ 124) (noncalendar : vif.val % 128 ≠ 108 ∧ vif.val % 128 ≠ 109)
    (valuePost : ValueInformation → Prop)
    (decodeValue : ∀ block : ValueInformationBlock, block.value_information.data = vif →
      chainBytes block.value_information_extension = vife →
      (∀ actual, block.value_information_extension = some actual → actual.val ≠ []) →
      block.plaintext_vife = none → vife.length ≤ 10 →
      ∃ value, ProductionProcessedHeader.values block = ok (.Ok value) ∧ valuePost value)
    (fieldSize : field.length = width.size.val) :
    ∃ record rest final, ProductionIteratorRun.Run ⟨0#usize, input, order⟩ (.Ok record :: rest) final ∧
      ReadingWith valuePost diff vif dife vife field order record ∧
      final.data = input ∧ final.msb_first = order ∧ final.offset.val = input.val.length := by
  have afterFirst := next_with_value_metadata input order width diff vif dife vife field tail wire low difValid vifValid
    binary noncalendar valuePost decodeValue fieldSize
  let post : Item → Usize → Prop := fun item _ => ∃ record,
    item = .Ok record ∧ ReadingWith valuePost diff vif dife vife field order record
  have initial : next ⟨0#usize, input, order⟩ ⦃ result => ∃ item count,
      StepResult ⟨0#usize, input, order⟩ item count result ∧ post item count ⦄ := by
    apply spec_mono afterFirst
    rintro _ ⟨record, after, rfl, reading, bytes, direction, cursor, _⟩
    have positive : 0 < after.offset.val := by omega
    have bounded : after.offset.val ≤ input.val.length := by
      rw [cursor, wire]
      simp only [wireBytes, List.length_cons, List.length_append]
      omega
    exact ⟨.Ok record, after.offset, ⟨rfl, bytes, direction, by simp, positive, bounded⟩, record, rfl, reading⟩
  obtain ⟨item, _, rest, final, run, ⟨record, rfl, reading⟩, bytes, direction, cursor⟩ :=
    ProductionBcdRecord.complete_from_next ascii block input order post chosen initial
  exact ⟨record, rest, final, run, reading, bytes, direction, cursor⟩

theorem complete_dife (ascii : ProductionVifWire.AsciiLaw) (block : UserDataBlock)
    (input : Slice U8) (order : Bool) (width : Width) (diff vif : U8) (dife vife field tail : List U8)
    (chosen : block.data_records = ok (some ⟨0#usize, input, order⟩))
    (wire : input.val = wireBytes diff vif dife vife (field ++ tail))
    (low : diff.val % 16 = width.dif.val) (difValid : WireChain diff dife) (vifValid : WireChain vif vife)
    (primary : ProductionPrimaryVif.admits vif) (noncalendar : vif.val % 128 ≠ 108 ∧ vif.val % 128 ≠ 109)
    (fieldSize : field.length = width.size.val) :
    ∃ record rest final, ProductionIteratorRun.Run ⟨0#usize, input, order⟩ (.Ok record :: rest) final ∧
      Reading diff vif dife vife field order record ∧
      final.data = input ∧ final.msb_first = order ∧ final.offset.val = input.val.length :=
  complete_with_value_metadata ascii block input order width diff vif dife vife field tail chosen wire low difValid vifValid
    (by have bound := primary.1; omega) noncalendar (Agrees vif vife)
    (fun vib head chain nonempty noText bound => primary_metadata vib vif vife head chain nonempty noText bound primary)
    fieldSize

theorem complete_clear_long_dife (ascii : ProductionVifWire.AsciiLaw)
    (link : Option extended_link_layer.ExtendedLinkLayer) (authentication : Option (Slice U8))
    (header : LongTplHeader) (input : Slice U8) (width : Width) (diff vif : U8) (dife vife field tail : List U8)
    (clear : header.is_encrypted = ok false)
    (wire : input.val = wireBytes diff vif dife vife (field ++ tail))
    (low : diff.val % 16 = width.dif.val) (difValid : WireChain diff dife) (vifValid : WireChain vif vife)
    (primary : ProductionPrimaryVif.admits vif) (noncalendar : vif.val % 128 ≠ 108 ∧ vif.val % 128 ≠ 109)
    (fieldSize : field.length = width.size.val) :
    ∃ record rest final, ProductionIteratorRun.Run ⟨0#usize, input, header.lsb_order⟩ (.Ok record :: rest) final ∧
      Reading diff vif dife vife field header.lsb_order record ∧
      final.data = input ∧ final.msb_first = header.lsb_order ∧ final.offset.val = input.val.length := by
  apply complete_dife ascii (.VariableDataStructureWithLongTplHeader link authentication header input)
    input header.lsb_order width diff vif dife vife field tail _ wire low difValid vifValid primary noncalendar fieldSize
  rw [selects_records]
  simp [selection, clear]

theorem dife_and_vife_example (input : Slice U8)
    (wire : input.val = [0xD2#u8, 0xFF#u8, 0x75#u8, 0x90#u8, 0xF7#u8, 0xF9#u8, 0x3D#u8,
      0x34#u8, 0x12#u8]) :
    next ⟨0#usize, input, false⟩ ⦃ outcome =>
      ∃ record dif vif value, outcome.1 = some (.Ok record) ∧ outcome.2.offset.val = 9 ∧
        record.data.value = some (.Number value) ∧ value.toBits = 0x40b2340000000000 ∧
        record.data_record_header.processed_data_record_header.data_information = some dif ∧
        record.data_record_header.processed_data_record_header.value_information = some vif ∧
        ProductionDifMetadata.observeRecord (.Ok dif) = .Ok
          ((191#64, 15#64, 3#64, false, 3), .MaximumValue, .Integer16Bit) ∧
        vif.decimal_scale_exponent.val = -2 ∧ vif.decimal_offset_exponent.val = -2 ⦄ := by
  let dife : List U8 := [0xFF#u8, 0x75#u8]
  let vife : List U8 := [0xF7#u8, 0xF9#u8, 0x3D#u8]
  have difValid : WireChain 0xD2#u8 dife := by
    unfold WireChain
    rw [ite_eq_left (by decide)]
    refine ⟨[0xFF#u8], 0x75#u8, rfl, by decide, ?_, by decide⟩
    intro extension member
    simp at member
    subst extension
    decide
  have vifValid : WireChain 0x90#u8 vife := by
    unfold WireChain
    rw [ite_eq_left (by decide)]
    refine ⟨[0xF7#u8, 0xF9#u8], 0x3D#u8, rfl, by decide, ?_, by decide⟩
    intro extension member
    simp at member
    rcases member with rfl | rfl <;> decide
  apply spec_mono (next_dife input false .bits16 0xD2#u8 0x90#u8 dife vife [0x34#u8, 0x12#u8] []
    wire rfl difValid vifValid (by unfold ProductionPrimaryVif.admits; decide) (by decide) rfl)
  rintro _ ⟨record, after, rfl, ⟨reading, _, dif, vif, placedDif, placedVif, modeled, adjusted⟩, _, _, cursor, _⟩
  have scale := congrArg Prod.fst (adjusted.2.2.2.trans
    ProductionExtendedPrimaryRecord.scale_offset_and_nonmetric_example.1)
  have offset := congrArg Prod.snd (adjusted.2.2.2.trans
    ProductionExtendedPrimaryRecord.scale_offset_and_nonmetric_example.1)
  exact ⟨record, dif, vif, _, rfl, cursor, reading, by decide, placedDif, placedVif, modeled, scale, offset⟩

#print axioms dif_metadata
#print axioms next_dife
#print axioms complete_dife
#print axioms complete_clear_long_dife
#print axioms dife_and_vife_example

end ProductionDifeRecord
