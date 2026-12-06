import ProductionFormatVifTotalProof
import ProductionWiredFormatProof
import VifMetadataOnFormat
import ProductionFormatValidationProof
import ProcessedOnFormatMessage
import HeaderStdOnFormatMessage
import DescriptorReadOnFormatMessage

open Aeneas Aeneas.Std Result WP m_bus_parser
open m_bus_application_layer m_bus_application_layer.compact m_bus_application_layer.data_information
open m_bus_application_layer.data_record m_bus_application_layer.value_information
open ProductionDescriptors ProductionVifWire

namespace ProductionWiredAsciiFormat

def sample (unit : U8) : Slice U8 :=
  Slice.from [1#u8, 0x7c#u8, 1#u8, unit] (by scalar_tac)

@[simp] theorem sample_bytes (unit : U8) : (sample unit).val = [1#u8, 0x7c#u8, 1#u8, unit] := rfl

def raw (vif : ValueInformationBlock) : RawDataRecordHeader := ⟨⟨⟨1#u8⟩, none⟩, some vif⟩

set_option linter.unusedSimpArgs false in
private theorem raw_joins (unit : U8)
    (out : core.result.Result ValueInformationBlock DataInformationError)
    (decoded : rawVif ((sample unit).drop 1#usize) = ok out) :
    rawHeader (sample unit) = ok (match out with | .Ok vif => .Ok (raw vif) | .Err e => .Err (.DataInformationError e)) := by
  have dib : DataInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from (sample unit) =
      ok (.Ok ⟨⟨1#u8⟩, none⟩) := by
    unfold DataInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from
    rw [ProductionHeaderStd.split_exact (sample unit)]
    simp [DataInformationField.Insts.CoreConvertFromU8.from, DataInformationField.has_extension, lift]
  unfold rawHeader RawDataRecordHeader.Insts.CoreConvertTryFromSharedASliceU8DataRecordError.try_from
  rw [dib]
  cases out <;>
    simp [decoded, DataInformationBlock.get_size, DataInformationField.is_special_function, lift,
      core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
      core.option.Option.ok_or, core.option.Option.as_ref, Slice.length,
      core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, variable_user_data.DataRecordError.Insts.CoreConvertFromDataInformationError.from, raw]

private theorem raw_vif (unit : U8) : ∃ out, rawVif ((sample unit).drop 1#usize) = ok out ∧
      plaintextBlock out (plaintextSpan [1#u8, unit]) := by
  have source := plaintext_only (fun _ => rfl) TrustedRustStdModel.slice_ascii_exact
    ((sample unit).drop 1#usize) [1#u8, unit] (by simp [sample, Slice.drop])
  generalize h : rawVif ((sample unit).drop 1#usize) = evaluation at source ⊢
  cases evaluation with
  | div => simp at source
  | vis event continuation => simp at source
  | ret out => exact ⟨out, rfl, by simpa only [spec_ok] using source⟩

def textualVif (unit : U8) : ValueInformationBlock :=
  ⟨⟨0x7c#u8⟩, none, some (Slice.from [1#u8, unit] (by scalar_tac))⟩

private theorem raw_valid (unit : U8) (ascii : unit.val < 128) :
    rawHeader (sample unit) = ok (.Ok (raw (textualVif unit))) := by
  obtain ⟨out, ran, result⟩ := raw_vif unit
  have span : plaintextSpan [1#u8, unit] = .ok [1#u8, unit] := by
    simp [plaintextSpan, ascii]
  rw [span] at result
  cases out with
  | Err _ => contradiction
  | Ok block =>
    have exactBlock : block = textualVif unit := by
      rcases block with ⟨⟨byte⟩, extensions, (_ | text)⟩
      · simp [plaintextBlock] at result
      · obtain ⟨bytes, noExtensions, plaintext⟩ := result
        have exactText : text = Slice.from [1#u8, unit] (by scalar_tac) := by
          apply Slice.ext
          exact Option.some.inj plaintext
        change byte = 124#u8 at bytes
        change extensions = none at noExtensions
        subst byte extensions text
        rfl
    rw [exactBlock] at ran
    exact raw_joins unit _ ran

private theorem raw_invalid (unit : U8) (nonAscii : ¬ unit.val < 128) :
    rawHeader (sample unit) = ok (.Err (.DataInformationError .InvalidValueInformation)) := by
  obtain ⟨out, ran, result⟩ := raw_vif unit
  have span : plaintextSpan [1#u8, unit] = .error .InvalidValueInformation := by
    simp [plaintextSpan, nonAscii]
  rw [span] at result
  cases out with
  | Ok _ => contradiction
  | Err error =>
    change error = .InvalidValueInformation at result
    subst error
    exact raw_joins unit _ ran

private theorem invalid_run (unit : U8) (nonAscii : ¬ unit.val < 128) :
    ProductionFormatValidation.Run ⟨sample unit⟩ false := by
  have rejected := bad_raw _ _ (raw_invalid unit nonAscii)
  let empty : FormatRecords := ⟨(Std.Array.empty U8).to_slice⟩
  have step : ProductionFormatValidation.next ⟨sample unit⟩ =
      ok (some (.Err (.DataInformationError .InvalidValueInformation)), empty) := by
    simp [ProductionFormatValidation.next, FormatRecords.Insts.CoreIterTraitsIteratorIteratorResultFormatRecordDataRecordError.next,
      core.slice.Slice.is_empty, rejected, Slice.length, empty, lift, bind_ok]
  exact .rejected step

def textualValue : ValueInformation :=
  ProductionVifMetadataPath.assemble
    { VifInfo.EMPTY with labels := Slice.from [.PlainText] (by scalar_tac) } VifInfo.EMPTY.units (Std.Array.empty U8).to_slice
    VifInfo.EMPTY.scale VifInfo.EMPTY.offset

set_option linter.unusedSimpArgs false in
private theorem processed_text (unit : U8) :
    ∃ header, processHeader (raw (textualVif unit)) = ok (.Ok header) := by
  have value : ProductionProcessedHeader.values (textualVif unit) = ok (.Ok textualValue) := by
    have coded : ValueInformationCoding.Insts.CoreConvertFromShared0ValueInformationField.from ⟨124#u8⟩ =
        ok .PlainText := by
      rw [ProductionVifMetadataPath.coding_exact]
      rfl
    simp [ProductionProcessedHeader.values, ProductionVifMetadataPath.convert,
      ValueInformation.Insts.CoreConvertTryFromShared0ValueInformationBlockDataInformationError.try_from,
      textualVif, proof_vif_prefix, coded, core.option.Option.Insts.CoreCloneClone.clone,
      ValueInformationField.Insts.CoreCloneClone.clone,
      proof_missing_first, core.option.Option.is_some, core.option.Option.is_none, head_vif_info, proof_nonprimary_vif,
      core.result.Result.Insts.CoreOpsTry.branch, lift, orthogonal_chain, core.option.Option.unwrap_or,
      core.slice.Slice.is_empty, Array.val_to_slice, Std.Array.empty, textualValue, ProductionVifMetadataPath.assemble]
    apply Slice.ext
    simp [Array.val_to_slice, Array.make, Array.from]
    rfl
  have processed := ProductionProcessedHeader.with_value (raw (textualVif unit)) (textualVif unit) rfl textualValue value
  change processHeader (raw (textualVif unit)) = _ at processed
  rw [processed]
  simp [raw, ProductionDifMetadata.without_extension]

private theorem add_usize (x y expected : Usize) (sum : x.val + y.val = expected.val) :
    x + y = ok expected := by
  have checked := Usize.add_spec (x := x) (y := y) (by rw [sum]; scalar_tac)
  cases outcome : x + y with
  | ret n =>
    rw [outcome, spec_ok] at checked
    rw [UScalar.eq_of_val_eq (checked.trans sum)]
  | div => simp [outcome] at checked
  | vis event continuation => simp [outcome] at checked

set_option linter.unusedSimpArgs false in
private theorem textual_size (unit : U8) : (raw (textualVif unit)).get_size = ok 4#usize := by
  have first : PlainTextValueInformationExtension.ascii_len (Slice.from [1#u8, unit] (by scalar_tac)) =
      ok 1#usize := by
    unfold PlainTextValueInformationExtension.ascii_len
    change (do
      let value ← ok (some 1#u8)
      match value with
      | none => ok 0#usize
      | some byte => ok (UScalar.cast .Usize byte)) = ok 1#usize
    simp only [bind_ok]
    congr 1
    apply UScalar.eq_of_val_eq
    scalar_tac
  simp [RawDataRecordHeader.get_size, raw, textualVif, DataInformationBlock.get_size,
    core.option.Option.as_ref, ValueInformationBlock.get_size, ValueInformationBlock.proof_extension_size,
    ValueInformationBlock.proof_plaintext_size, first, bind_ok,
    add_usize 1#usize 0#usize 1#usize rfl,
    add_usize 1#usize 1#usize 2#usize rfl,
    add_usize 1#usize 2#usize 3#usize rfl,
    add_usize 1#usize 3#usize 4#usize rfl]

private theorem valid_run (unit : U8) (ascii : unit.val < 128) :
    ProductionFormatValidation.Run ⟨sample unit⟩ true := by
  obtain ⟨header, processed⟩ := processed_text unit
  have checked := parsed (sample unit) (raw (textualVif unit)) header 4#usize
    (raw_valid unit ascii) processed (textual_size unit)
  have fits : (4#usize : Usize).val ≤ (sample unit).val.length := by simp
  simp only [fits, ↓reduceIte] at checked
  cases parsedResult : read_descriptor (sample unit) with
  | div => simp [parsedResult] at checked
  | vis event continuation => simp [parsedResult] at checked
  | ret result =>
    rw [parsedResult, spec_ok] at checked
    cases result with
    | Err _ => contradiction
    | Ok result =>
      obtain ⟨record, rest⟩ := result
      have empty : rest.val = [] := by simpa using checked.2.2
      have step : ProductionFormatValidation.next ⟨sample unit⟩ =
          ok (some (.Ok record), ⟨rest⟩) := by
        simp [ProductionFormatValidation.next, FormatRecords.Insts.CoreIterTraitsIteratorIteratorResultFormatRecordDataRecordError.next,
          core.slice.Slice.is_empty, Slice.length, parsedResult]
      apply ProductionFormatValidation.Run.descriptor step
      apply ProductionFormatValidation.Run.exhausted (rest := ⟨rest⟩)
      simp [ProductionFormatValidation.next, FormatRecords.Insts.CoreIterTraitsIteratorIteratorResultFormatRecordDataRecordError.next,
        core.slice.Slice.is_empty, Slice.length, empty]

theorem validation (unit : U8) :
    ProductionFormatValidation.validDescriptors (sample unit).val = decide (unit.val < 128) := by
  by_cases ascii : unit.val < 128
  · rw [ProductionFormatValidation.wire_agreement (valid_run unit ascii)]
    simp [ascii]
  · rw [ProductionFormatValidation.wire_agreement (invalid_run unit ascii)]
    simp [ascii]

open m_bus_parser.mbus_data m_bus_parser.wired_mbus_link_layer m_bus_parser.m_bus_core
open ProductionWiredRoot ProductionWiredFormat

def textualTail (low high unit : U8) : List U8 :=
  0#u8 :: low :: high :: (sample unit).val

theorem from_wire_with_scalar_ascii (wire : Slice U8) (strict : Bool) (control low high unit : U8)
    (function : Function) (address : Address)
    (link : ProductionWired.predict wire.val = .payload control function address
      (0x69#u8 :: textualTail low high unit))
    (signature : low.val + 256 * high.val = (CompactSignature.signature (sample unit).val).toNat) :
    ∃ frame body, ProductionWired.carries control function address (0x69#u8 :: textualTail low high unit) (.Ok frame) ∧
      payload frame = some body ∧ body.val = 0x69#u8 :: textualTail low high unit ∧
      parse strict wire = ok (ProductionWiredPayload.packetResult strict frame
        (if unit.val < 128 then
          .Ok (.ApplicationMessage ⟨0x69#u8, .Format, .None, none, none, body.drop 1#usize⟩)
        else .Err (.InvalidPayload (toStr "format descriptor")))) := by
  have metadata : ProductionFormatValidation.MetadataReturns := fun bytes _ => ProductionDescriptors.metadata_returns bytes
  obtain ⟨frame, body, decoded, fields, carried, bytes, _, agrees, ran⟩ :=
    exact_result wire strict control function address _ link _
      (ProductionFormatValidation.validation_exact TrustedRustStdModel.slice_ascii_exact metadata)
  refine ⟨frame, body, fields, carried, bytes, ?_⟩
  rw [ran]
  have shape := agrees
  change ProductionFormatFrame.afterSignature ProductionFormatValidation.validDescriptors
    0#u8 low high (sample unit).val decoded at shape
  simp only [ProductionFormatFrame.afterSignature, signature, ne_self_iff_false, ↓reduceIte] at shape
  rw [validation] at shape
  by_cases ascii : unit.val < 128
  · cases decoded <;> simp_all [applicationResult]
  · simp [ascii] at shape
    rw [shape]
    simp [applicationResult, ascii]

def textualOutcome (body : Slice U8) (stored computed : U16) (unit : U8) : Application :=
  if stored ≠ computed then .Err (.ChecksumMismatch stored computed)
  else if unit.val < 128 then
    .Ok (.ApplicationMessage ⟨0x69#u8, .Format, .None, none, none, body.drop 1#usize⟩)
  else .Err (.InvalidPayload (toStr "format descriptor"))

theorem from_wire_all_signatures (wire : Slice U8) (strict : Bool) (control low high unit : U8)
    (function : Function) (address : Address)
    (link : ProductionWired.predict wire.val = .payload control function address
      (0x69#u8 :: textualTail low high unit)) :
    ∃ (frame : WiredFrame) (body : Slice U8) (stored computed : U16),
      ProductionWired.carries control function address (0x69#u8 :: textualTail low high unit) (.Ok frame) ∧
      payload frame = some body ∧ body.val = 0x69#u8 :: textualTail low high unit ∧
      stored.val = low.val + 256 * high.val ∧
      computed.val = (CompactSignature.signature (sample unit).val).toNat ∧
      parse strict wire = ok (ProductionWiredPayload.packetResult strict frame
        (textualOutcome body stored computed unit)) := by
  have metadata : ProductionFormatValidation.MetadataReturns := fun bytes _ => ProductionDescriptors.metadata_returns bytes
  obtain ⟨frame, body, decoded, fields, carried, bytes, _, agrees, ran⟩ :=
    exact_result wire strict control function address _ link _
      (ProductionFormatValidation.validation_exact TrustedRustStdModel.slice_ascii_exact metadata)
  change ProductionFormatFrame.afterSignature ProductionFormatValidation.validDescriptors
    0#u8 low high (sample unit).val decoded at agrees
  by_cases signature : low.val + 256 * high.val = (CompactSignature.signature (sample unit).val).toNat
  · let word : U16 := ⟨CompactSignature.signature (sample unit).val⟩
    have value : word.val = (CompactSignature.signature (sample unit).val).toNat := rfl
    refine ⟨frame, body, word, word, fields, carried, bytes, value.trans signature.symm, value, ?_⟩
    rw [ran]
    simp only [ProductionFormatFrame.afterSignature, signature, ne_self_iff_false, ↓reduceIte,
      validation] at agrees
    by_cases ascii : unit.val < 128
    · cases decoded <;> simp_all [applicationResult, textualOutcome]
    · simp [ascii] at agrees
      rw [agrees]
      simp [applicationResult, textualOutcome, ascii]
  · have mismatch : (low.val + 256 * high.val ≠ (CompactSignature.signature (sample unit).val).toNat) = True :=
      eq_true signature
    simp only [ProductionFormatFrame.afterSignature, mismatch, ite_true] at agrees
    cases decoded with
    | Ok value => contradiction
    | Err error =>
      cases error <;> try contradiction
      case ChecksumMismatch stored computed _ =>
        obtain ⟨storedValue, computedValue⟩ := agrees
        have different : stored ≠ computed := by
          intro same
          exact signature (storedValue.symm.trans ((congrArg UScalar.val same).trans computedValue))
        exact ⟨frame, body, stored, computed, fields, carried, bytes, storedValue, computedValue,
          by simpa [textualOutcome, different, applicationResult] using ran⟩

def rawMetreFormat : Slice U8 :=
  Slice.from [0x68#u8, 0x0a#u8, 0x0a#u8, 0x68#u8, 0x08#u8, 0x01#u8, 0x69#u8, 0#u8,
    0x73#u8, 0x49#u8, 0x01#u8, 0x7c#u8, 0x01#u8, 0x6d#u8, 0x19#u8, 0x16#u8] (by scalar_tac)

def rawNonAsciiFormat : Slice U8 :=
  Slice.from [0x68#u8, 0x0a#u8, 0x0a#u8, 0x68#u8, 0x08#u8, 0x01#u8, 0x69#u8, 0#u8,
    0x2a#u8, 0xd8#u8, 0x01#u8, 0x7c#u8, 0x01#u8, 0xff#u8, 0xf1#u8, 0x16#u8] (by scalar_tac)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem raw_metre_format (strict : Bool) :
    ∃ (packet : Packet) (body : Slice U8), parse strict rawMetreFormat = ok (.Ok packet) ∧
      body.val = 0x69#u8 :: textualTail 0x73#u8 0x49#u8 0x6d#u8 ∧
      packet.user_data = some (.ApplicationMessage ⟨0x69#u8, .Format, .None, none, none, body.drop 1#usize⟩) := by
  obtain ⟨frame, body, _, _, exactBytes, parsed⟩ :=
    from_wire_with_scalar_ascii rawMetreFormat strict 8#u8 0x73#u8 0x49#u8 0x6d#u8
      (.RspUd false false) (.Primary 1#u8) (by rfl) (by decide)
  simp [ProductionWiredPayload.packetResult] at parsed
  exact ⟨_, body, parsed, exactBytes, rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem raw_nonascii_format :
    parse true rawNonAsciiFormat = ok (.Err (.ApplicationLayerError (.InvalidPayload (toStr "format descriptor")))) := by
  obtain ⟨_, _, _, _, _, parsed⟩ :=
    from_wire_with_scalar_ascii rawNonAsciiFormat true 8#u8 0x2a#u8 0xd8#u8 0xff#u8
      (.RspUd false false) (.Primary 1#u8) (by rfl) (by decide)
  simpa [ProductionWiredPayload.packetResult] using parsed

#print axioms validation
#print axioms from_wire_with_scalar_ascii
#print axioms from_wire_all_signatures
#print axioms raw_metre_format
#print axioms raw_nonascii_format

end ProductionWiredAsciiFormat
