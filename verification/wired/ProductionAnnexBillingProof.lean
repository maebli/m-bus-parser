import ProductionWiredDescriptorRecordProof
import ProductionWiredClearRecordsProof
import PrimaryOnWiredInteger
import ProductionWiredTransportPayloadProof

open Aeneas Aeneas.Std Result WP m_bus_parser mbus_data
open wired_mbus_link_layer m_bus_core m_bus_application_layer
open data_information data_record value_information variable_user_data
open ProductionRecordIterator ProductionMetadataIterator ProductionWiredRoot

namespace ProductionAnnexBilling

def dife : List U8 := [0x82#u8, 0x00#u8]

def dif (packed : Bool) : U8 := if packed then 0xCB#u8 else 0xC2#u8

def headerTail (packed : Bool) : List U8 :=
  if packed then [0x06#u8] else [0xFB#u8, 0x00#u8]

def valueBytes (packed : Bool) : List U8 :=
  if packed then [0x00#u8, 0x23#u8, 0x01#u8] else [0x7B#u8, 0x00#u8]

def recordBytes (packed : Bool) : List U8 := dif packed :: dife ++ headerTail packed ++ valueBytes packed

def mantissa (packed : Bool) : Nat := if packed then 12300 else 123

def scale (packed : Bool) : Int := if packed then 3 else 5

def units : List value_information.Unit := [⟨.Watt, 1#i32⟩, ⟨.Hour, 1#i32⟩]

def code (packed : Bool) : DataFieldCoding := if packed then .BCD6Digit else .Integer16Bit

def extensions : Slice U8 := Slice.from dife (by unfold dife; scalar_tac)

private theorem dib (input : Slice U8) (packed : Bool) (tail : List U8)
    (wire : input.val = recordBytes packed ++ tail) :
    ProductionDib.parse input = ok (.Ok ⟨⟨dif packed⟩, some extensions⟩) := by
  have split : core.slice.Slice.split_first input ⦃ ProductionDib.splitAgrees input.val ⦄ := by
    rw [ProductionHeaderStd.split_exact input]
    cases packed <;> simp [spec_ok, ProductionDib.splitAgrees, wire, recordBytes, dife, dif]
  have checked := ProductionDib.header_correct input split ProductionHeaderStd.dife_count_exact
  obtain ⟨result, returned, agrees⟩ := ProductionIteratorClosure.result_exists checked
  have same : result = .Ok ⟨⟨dif packed⟩, some extensions⟩ := by
    cases packed <;> cases result <;>
      simp [ProductionDib.headerAgrees, ProductionDib.continued, wire, recordBytes,
        dife, dif, headerTail, valueBytes, extensions] at agrees ⊢
    all_goals
      rename_i actual
      rcases actual with ⟨⟨current⟩, extension⟩
      cases extension with
      | none => contradiction
      | some bytes =>
          obtain ⟨head, span⟩ := agrees
          change current = _ at head
          subst current
          congr
          exact Slice.ext _ _ span
  simpa [same] using returned

def selector : Slice U8 := Slice.from [0x00#u8] (by scalar_tac)

def vib (packed : Bool) : ValueInformationBlock :=
  if packed then ⟨⟨0x06#u8⟩, none, none⟩
  else ⟨⟨0xFB#u8⟩, some selector, none⟩

def raw (packed : Bool) : RawDataRecordHeader :=
  ⟨⟨⟨dif packed⟩, some extensions⟩, some (vib packed)⟩

private theorem raw_vib (input : Slice U8) (packed : Bool) (tail : List U8)
    (wire : input.val = recordBytes packed ++ tail) :
    ProductionVifWire.rawVif (input.drop 3#usize) = ok (.Ok (vib packed)) := by
  cases packed
  · have bytes : (input.drop 3#usize).val = 0xFB#u8 :: 0#u8 :: (valueBytes false ++ tail) := by
      simp [wire, recordBytes, dif, dife, headerTail, Slice.drop]
    have checked := ProductionVifWire.binary_extensions (fun _ => rfl)
      ProductionHeaderStd.vif_scan_exact ProductionHeaderStd.vife_len_exact
      (input.drop 3#usize) 0xFB#u8 _ bytes (by decide) (by decide)
    obtain ⟨result, returned, agrees⟩ := ProductionIteratorClosure.result_exists checked
    have same : result = .Ok (vib false) := by
      cases result with
      | Err error =>
        simp +decide [ProductionVifWire.extensionBlock, ProductionVifWire.extensionSpan, ProductionVifWire.findTerminator, List.findIdx?, List.findIdx?.go, valueBytes] at agrees
      | Ok block =>
        rcases block with ⟨⟨head⟩, ext, text⟩
        simp +decide [ProductionVifWire.extensionBlock, ProductionVifWire.extensionSpan, ProductionVifWire.findTerminator, List.findIdx?, List.findIdx?.go, valueBytes] at agrees
        obtain ⟨rfl, ⟨part, rfl, span⟩, rfl⟩ := agrees
        have exactPart : part = selector := Slice.ext _ _ (by simpa [selector] using span)
        simp [vib, exactPart]
    simpa [same] using returned
  · have bytes : (input.drop 3#usize).val = 0x06#u8 :: (valueBytes true ++ tail) := by
      simp [wire, recordBytes, dif, dife, headerTail, Slice.drop]
    exact ProductionVifWire.single_byte_block (fun _ => rfl) _ _ _ bytes (by decide) (by decide)

private theorem dib_sized (packed : Bool) :
    DataInformationBlock.get_size ⟨⟨dif packed⟩, some extensions⟩ = ok 3#usize := by
  rw [DataInformationBlock.get_size]
  simp [core.option.Option.as_ref, bind_ok, extensions, dife, proof_dife_len,
    DataInformationFieldExtensions.Insts.CoreIterTraitsIteratorIteratorDataInformationFieldExtension.size_hint,
    massert]
  change 1#usize + 2#usize = ok 3#usize
  obtain ⟨sum, returned, equal⟩ := ProductionIteratorClosure.result_exists
    (Usize.add_spec (x := 1#usize) (y := 2#usize) (by scalar_tac))
  have same : sum = 3#usize := UScalar.eq_of_val_eq equal
  simpa [same] using returned

theorem raw_header (input : Slice U8) (packed : Bool) (tail : List U8)
    (wire : input.val = recordBytes packed ++ tail) :
    ProductionConsumption.rawHeader input = ok (.Ok (raw packed)) := by
  have decoded : DataInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from input =
      ok (.Ok ⟨⟨dif packed⟩, some extensions⟩) := dib input packed tail wire
  have value : ValueInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from
      (input.drop 3#usize) = ok (.Ok (vib packed)) := raw_vib input packed tail wire
  have enough : 3 ≤ input.val.length := by cases packed <;>
    simp [wire, recordBytes, dif, dife, headerTail, valueBytes]
  have ordinary : DataInformationField.is_special_function ⟨dif packed⟩ = ok false := by
    cases packed <;> simp [ProductionRecordIterator.special_flag, dif]
  simp [ProductionConsumption.rawHeader, RawDataRecordHeader.Insts.CoreConvertTryFromSharedASliceU8DataRecordError.try_from,
    decoded, dib_sized, ordinary, core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    enough, value, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, raw]

def register (data : DataInformation) (packed : Bool) : Prop :=
  data.storage_number.val = 5 ∧ data.tariff.val = 0 ∧ data.device.val = 0 ∧
    data.function_field = .InstantaneousValue ∧ data.data_field_coding = code packed

def energy (metadata : ValueInformation) (packed : Bool) : Prop :=
  metadata.head_labels.val = [.Energy] ∧ metadata.head_units.val = units ∧
    metadata.decimal_scale_exponent.val = scale packed ∧ metadata.decimal_offset_exponent.val = 0 ∧
    metadata.orthogonal.val = []

private theorem decoded_dif (packed : Bool) :
    ∃ data, ProductionDifMetadata.convert (raw packed).data_information_block = ok (.Ok data) ∧
      register data packed := by
  have split : ProductionDifeScan.SliceFirst := by
    intro bytes
    rw [ProductionHeaderStd.split_exact bytes]
    cases wire : bytes.val <;> simp [spec_ok, wire]
  have residual : ProductionDifeScan.EmptyResidual :=
    TrustedProductionFieldSize.option_residual_correct _ none
  obtain ⟨result, returned, exactDif⟩ := ProductionIteratorClosure.result_exists
    (ProductionDifMetadata.decoded split residual (raw packed).data_information_block)
  have expected :
      ProductionDifMetadata.observeRecord result =
        .Ok ((5#64, 0#64, 0#64, false, 3), .InstantaneousValue, code packed) := by
    cases packed <;> exact exactDif
  cases result with
  | Err error => contradiction
  | Ok data =>
    refine ⟨data, returned, ?_⟩
    simp [ProductionDifMetadata.observeRecord, ProductionDifeScan.fields] at expected
    have observed := core.result.Result.Ok.inj expected
    exact ⟨congrArg (fun x : ProductionDifMetadata.Reading => x.1.1.toNat) observed,
      congrArg (fun x : ProductionDifMetadata.Reading => x.1.2.1.toNat) observed,
      congrArg (fun x : ProductionDifMetadata.Reading => x.1.2.2.1.toNat) observed,
      congrArg (fun x : ProductionDifMetadata.Reading => x.2.1) observed,
      congrArg (fun x : ProductionDifMetadata.Reading => x.2.2) observed⟩

private theorem decoded_vif (packed : Bool) :
    ∃ value, ProductionProcessedHeader.values (vib packed) = ok (.Ok value) ∧ energy value packed := by
  cases packed
  · let labels : Slice ValueLabel := Slice.from [.Energy] (by scalar_tac)
    let dimensions : Slice value_information.Unit := Slice.from units (by unfold units; scalar_tac)
    let empty : Slice U8 := Slice.from [] (by simp)
    let wanted : ValueInformation := ⟨labels, dimensions, empty, 5#isize, 0#isize⟩
    refine ⟨wanted, ?_, by simp [wanted, labels, dimensions, empty, energy, scale]⟩
    have alternate := ProductionVifMetadataPath.alternate_head_dispatch (some 0#u8) none
    have first : proof_vif_prefix (some selector) = ok (some 0#u8, none) := by
      exact (ProductionVifMetadataPath.prefix_exact (fun _ => rfl) (by intro x; cases x <;> rfl)) _
    have option : ProductionVifMetadataPath.OptionTryLaw := by
      constructor
      · intro item
        cases item <;> rfl
      · exact TrustedProductionFieldSize.option_residual_correct _ none
    obtain ⟨orthogonal, returned, bytes⟩ := ProductionVifMetadataPath.orthogonal_exact
      ProductionHeaderStd.split_exact option .AlternateVIFExtension (some selector)
    have noneLeft : orthogonal = empty := Slice.ext _ _ (by
      simpa [ProductionVifMetadataPath.orthogonalBytes, ProductionVifMetadataPath.orthogonalDrop, selector, empty] using bytes)
    rw [noneLeft] at returned
    simp +decide [ProductionProcessedHeader.values, vib, wanted,
      ValueInformation.Insts.CoreConvertTryFromShared0ValueInformationBlockDataInformationError.try_from,
      ProductionVifMetadataPath.coding_exact, ProductionVifMetadataPath.codingOf,
      core.option.Option.Insts.CoreCloneClone.clone, ValueInformationFieldExtensions.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneShared.clone, ValueInformationField.Insts.CoreCloneClone.clone, core.clone.impls.CloneU8.clone,
      first, proof_missing_first, alternate, proof_alternate_head, proof_alternate_head_0, lift,
      core.result.Result.Insts.CoreOpsTry.branch, returned, core.slice.Slice.is_empty,
      labels, dimensions, empty, units, VifInfo.EMPTY, Array.to_slice, Array.make, Std.Array.empty]
    split <;> simp_all +decide [bind_ok]
  · have admits : ProductionPrimaryVif.admits 0x06#u8 := by unfold ProductionPrimaryVif.admits; decide
    obtain ⟨result, returned, agrees⟩ := ProductionIteratorClosure.result_exists
      (ProductionPrimaryVif.without_extensions 0x06#u8 admits)
    cases result with
    | Err err => contradiction
    | Ok value =>
      refine ⟨value, returned, ?_⟩
      simpa [energy, scale, units, ProductionPrimaryVif.publicAgrees, ProductionPrimaryVif.ordinary,
        ProductionPrimaryVif.one] using agrees

def headerWidth (packed : Bool) : Usize := if packed then 4#usize else 5#usize

def fieldWidth (packed : Bool) : Usize := if packed then 3#usize else 2#usize

private theorem raw_size (packed : Bool) : (raw packed).get_size = ok (headerWidth packed) := by
  have bounded : ProductionRawHeader.rawSize (raw packed) ≤ Usize.max := by
    have cap : 5 ≤ Usize.max := by scalar_tac
    cases packed <;>
      simp [ProductionRawHeader.rawSize, ProductionRawHeader.difSize, ProductionRawHeader.vifSize,
        ProductionRawHeader.extSize, raw, vib, extensions, selector, dife] <;> omega
  obtain ⟨size, returned, exactSize⟩ := ProductionIteratorClosure.result_exists
    (ProductionRawHeader.raw_exact ProductionDifeLength.dife_len_exact (fun _ => rfl) _ bounded)
  have same : size = headerWidth packed := UScalar.eq_of_val_eq (by
    cases packed <;> exact exactSize.1)
  simpa [same] using returned

private theorem processed (packed : Bool) :
    ∃ data value,
      ProductionConsumption.processedHeader (raw packed) = ok (.Ok ⟨some data, some value⟩) ∧
      register data packed ∧ energy value packed := by
  obtain ⟨data, ran, reading⟩ := decoded_dif packed
  obtain ⟨value, observed, metadata⟩ := decoded_vif packed
  have assembly := ProductionProcessedHeader.with_value (raw packed) (vib packed) rfl value observed
  have unchanged : ProductionProcessedHeader.adjusted (vib packed) data = data := by
    cases packed <;> simp [ProductionProcessedHeader.adjusted, vib, ProductVifProof.calendarCoding]
  simp only [ran, bind_ok, unchanged] at assembly
  exact ⟨data, value, assembly, reading, metadata⟩

private theorem field (input : Slice U8) (packed : Bool) (tail : List U8)
    (wire : input.val = valueBytes packed ++ tail) :
    ∃ data, (code packed).parse_with_order input false = ok (.Ok data) ∧
      data.size = fieldWidth packed ∧ data.value = some (.Number (if packed then 12300.0 else 123.0)) := by
  obtain ⟨result, returned, observed⟩ :=
    ProductionIteratorClosure.result_exists (ProductionFields.ordered (code packed) input false)
  cases packed
  · have predicted : ProductionFields.outcome (code false) input false =
        ProductionIntegerPublic.agrees input.val 2 0 false := rfl
    rw [predicted] at observed
    cases result with
    | Err error => simp [ProductionIntegerPublic.agrees, wire, valueBytes] at observed
    | Ok data =>
      simp [ProductionIntegerPublic.agrees, wire, valueBytes] at observed
      refine ⟨data, returned, UScalar.eq_of_val_eq observed.1, observed.2.trans ?_⟩
      congr 2
  · have predicted : ProductionFields.outcome (code true) input false =
        ProductionBcd.fastAgrees input.val false 3 1 := rfl
    rw [predicted] at observed
    have valid : ProductionBcd.magnitude [0x01#u8, 0x23#u8, 0#u8] = .Ok (12300, false) := rfl
    cases result with
    | Err error => simp [ProductionBcd.fastAgrees, wire, valueBytes, valid] at observed
    | Ok data =>
      simp only [ProductionBcd.fastAgrees, wire, valueBytes, Bool.false_eq_true, ite_false] at observed
      have enough : 3 ≤ ([0#u8, 35#u8, 1#u8] ++ tail).length := by simp
      simp only [enough, ite_true] at observed
      obtain ⟨mag, negative, sign, digits, exactSign, size, reading⟩ := observed
      have exactDigits := core.result.Result.Ok.inj digits
      have unmarked : negative = false := congrArg Prod.snd exactDigits
      have equal : mag = 12300#u64 := UScalar.eq_of_val_eq (congrArg Prod.fst exactDigits)
      have signOne : sign = 1#i32 := IScalar.eq_of_val_eq (by simpa [unmarked] using exactSign)
      refine ⟨data, returned, UScalar.eq_of_val_eq size, reading.trans ?_⟩
      rw [equal, signOne]
      congr 2

def Reading (packed : Bool) (record : DataRecord) : Prop :=
  record.raw_bytes.val = recordBytes packed ∧
  record.data.value = some (.Number (if packed then 12300.0 else 123.0)) ∧
  ∃ data value,
    record.data_record_header.processed_data_record_header = ⟨some data, some value⟩ ∧
    register data packed ∧ energy value packed

def equivalentWh : Nat := 12300000

theorem same_energy_wh (packed : Bool) : mantissa packed * 10 ^ (scale packed).toNat = equivalentWh := by
  cases packed <;> decide

theorem next_billing (input : Slice U8) (packed : Bool) (tail : List U8)
    (wire : input.val = recordBytes packed ++ tail) :
    next ⟨0#usize, input, false⟩ ⦃ result =>
      ∃ record, Reading packed record ∧ StepResult ⟨0#usize, input, false⟩ (.Ok record) 7#usize result ∧
        result.2.data.val.drop result.2.offset.val = tail ⦄ := by
  let state : DataRecords := ⟨0#usize, input, false⟩
  have zero : state.data.drop state.offset = input := by apply Slice.ext; simp [state, Slice.drop]
  have inside : state.offset.val < state.data.val.length := by
    cases packed <;> simp [state, wire, recordBytes, dif, dife, headerTail, valueBytes]
  have ordinary : state.data.val[state.offset.val].val % 16 ≠ 15 := by
    cases packed <;> simp [state, wire, recordBytes, dif, dife, headerTail, valueBytes]
  have body : (input.drop (headerWidth packed)).val = valueBytes packed ++ tail := by
    cases packed <;> simp [headerWidth, Slice.drop, wire, recordBytes, dif, dife, headerTail]
  have fits : (headerWidth packed).val ≤ input.val.length - state.offset.val := by
    cases packed <;> simp [state, wire, recordBytes, dif, dife, headerTail, valueBytes, headerWidth]
  obtain ⟨data, units, decoded, tags, dimensions⟩ := processed packed
  obtain ⟨field, value, width, reading⟩ := field (input.drop (headerWidth packed)) packed tail body
  have ran : (ProductionRecordCompleteRun.coding ⟨some data, some units⟩).parse_with_order
      ((state.data.drop state.offset).drop (headerWidth packed)) state.msb_first = ok (.Ok field) := by
    simpa [zero, state, ProductionRecordCompleteRun.coding, tags.2.2.2.2] using value
  apply spec_mono (ProductionWiredDescriptorRecord.value_at_offset state inside ordinary (raw packed)
    ⟨some data, some units⟩ (headerWidth packed) field (zero ▸ raw_header input packed tail wire) decoded (raw_size packed)
    (by simpa [state] using fits) ran)
  rintro result ⟨_, actual, bytes, relabelled, _, rawBytes, exactSize, step⟩
  have clean : actual = field := by
    simpa [ProductionWiredDescriptorRecord.ValueOutcome, reading] using relabelled
  subst actual
  have seven : bytes.len = 7#usize := by
    apply UScalar.eq_of_val_eq
    change bytes.val.length = 7
    rw [exactSize, width]
    cases packed <;> rfl
  have exactRecord : bytes.val = recordBytes packed := by
    have total : (headerWidth packed).val + field.size.val = (recordBytes packed).length := by
      rw [width]
      cases packed <;> rfl
    simpa [state, wire, total] using rawBytes
  rw [seven] at step
  refine ⟨_, ⟨exactRecord, reading, data, units, rfl, tags, dimensions⟩, step, ?_⟩
  obtain ⟨_, dataEq, _, cursor, _, _⟩ := step
  change result.2.data = input at dataEq
  change result.2.offset.val = 7 at cursor
  rw [dataEq, cursor, wire]
  cases packed <;> rfl

theorem from_wire (wire : Slice U8) (strict packed : Bool) (control ci : U8)
    (function : Function) (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address
      (ci :: (recordBytes packed ++ tail))) (plain : ci = 0x51#u8 ∨ ci = 0x78#u8) :
    ∃ packet state, parse strict wire = ok (.Ok packet) ∧ packet.data_records = some state ∧
      next state ⦃ result => ∃ record, Reading packed record ∧ StepResult state (.Ok record) 7#usize result ∧
        result.2.data.val.drop result.2.offset.val = tail ⦄ := by
  obtain ⟨frame, body, _, _, exactBytes, parsed⟩ := ProductionWiredClearRecords.from_wire
    wire strict control ci function address (recordBytes packed ++ tail) link plain
  exact ⟨_, ⟨0#usize, body.drop 1#usize, false⟩, parsed, rfl,
    next_billing (body.drop 1#usize) packed tail exactBytes⟩

theorem normalized_reading (packed : Bool) (record : DataRecord) (checked : Reading packed record) :
    ∃ reading : Float, ∃ value : ValueInformation,
      record.data.value = some (.Number reading) ∧
      record.data_record_header.processed_data_record_header.value_information = some value ∧
      value.head_units.val = units ∧
      reading * (if value.decimal_scale_exponent.val = 5 then 100000.0 else 1000.0) = 12300000.0 := by
  obtain ⟨_, decoded, data, value, placed, _, _, dimensions, exponent, _, _⟩ := checked
  refine ⟨_, value, decoded, ?_, dimensions, ?_⟩
  · rw [placed]
  · rw [exponent]
    cases packed <;> rfl

theorem short_from_wire (wire : Slice U8) (strict packed : Bool) (control ci : U8)
    (function : Function) (address : Address)
    (access status low high : U8) (application tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: application))
    (supported : ProductionShortApplication.ShortCI ci)
    (header : (ci :: application).drop (ProductionShortApplication.headerStart ci).val =
      access :: status :: low :: high :: recordBytes packed ++ tail)
    (clear : ProductionTransportPayload.wireEncrypted low high = false) :
    ∃ packet state, parse strict wire = ok (.Ok packet) ∧ packet.data_records = some state ∧
      next state ⦃ result => ∃ record, Reading packed record ∧ StepResult state (.Ok record) 7#usize result ∧
        result.2.data.val.drop result.2.offset.val = tail ⦄ := by
  obtain ⟨_, packet, _, body, _, parsed, _, _, bytes, selected⟩ :=
    ProductionWiredTransportPayload.short_from_wire wire strict control ci function address
      access status low high application (recordBytes packed ++ tail) link supported header
  exact ⟨packet, ⟨0#usize, body, false⟩, parsed, by simpa [clear] using selected,
    next_billing body packed tail bytes⟩

theorem long_from_wire (wire : Slice U8) (strict packed : Bool) (control ci : U8)
    (function : Function) (address : Address) (route : ControlInformation)
    (a b c d m0 m1 version device access status low high : U8) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address
      (ci :: a :: b :: c :: d :: m0 :: m1 :: version :: device :: access :: status :: low :: high ::
        recordBytes packed ++ tail))
    (supported : ProductionLongApplication.Route ci route false)
    (identity : MeterIdentification.decimalValue 0
      (ProductionLongApplication.idBytes a b c d false).val.reverse = .ok identification)
    (clear : ProductionTransportPayload.wireEncrypted low high = false) :
    ∃ packet state, parse strict wire = ok (.Ok packet) ∧ packet.data_records = some state ∧
      next state ⦃ result => ∃ record, Reading packed record ∧ StepResult state (.Ok record) 7#usize result ∧
        result.2.data.val.drop result.2.offset.val = tail ⦄ := by
  obtain ⟨_, packet, _, body, _, parsed, _, _, bytes, selected⟩ :=
    ProductionWiredTransportPayload.long_from_wire wire strict control ci function address route false
      a b c d m0 m1 version device access status low high (recordBytes packed ++ tail) link supported identity
  exact ⟨packet, ⟨0#usize, body, false⟩, parsed, by simpa [clear] using selected,
    next_billing body packed tail bytes⟩

def telegramBytes (packed : Bool) : List U8 :=
  [0x68#u8, 10#u8, 10#u8, 0x68#u8, 0x08#u8, 0x01#u8, 0x78#u8] ++
    recordBytes packed ++ [if packed then 0xF8#u8 else 0x3B#u8, 0x16#u8]

def telegram (packed : Bool) : Slice U8 :=
  Slice.from (telegramBytes packed) (by
    cases packed <;> unfold telegramBytes recordBytes headerTail dife dif valueBytes <;> scalar_tac)

theorem telegram_correct (packed strict : Bool) :
    ∃ packet state, parse strict (telegram packed) = ok (.Ok packet) ∧ packet.data_records = some state ∧
      next state ⦃ result => ∃ record, Reading packed record ∧ StepResult state (.Ok record) 7#usize result ∧
        result.2.data.val.drop result.2.offset.val = [] ⦄ := by
  have link : ProductionWired.predict (telegram packed).val =
      .payload 8#u8 (.RspUd false false) (ProductionShortFrame.wireAddress 1#u8)
        (0x78#u8 :: (recordBytes packed ++ [])) := by
    cases packed <;> rfl
  exact from_wire (telegram packed) strict packed 8#u8 0x78#u8 (.RspUd false false)
    (ProductionShortFrame.wireAddress 1#u8) [] link (Or.inr rfl)

#print axioms next_billing
#print axioms from_wire
#print axioms telegram_correct
#print axioms short_from_wire
#print axioms long_from_wire

end ProductionAnnexBilling
