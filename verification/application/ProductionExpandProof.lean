import VifHeadOnExpand
import VifOnExpand
import ProductionProcessedHeaderProof
import CompactRawHeaderProof
import CompactTraversalProof
import CompactPaddingProof
import SizeOnExpand
import SignatureOnExpand
import CompactWriterRunProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer

namespace ProductionExpand

abbrev ParseError := m_bus_application_layer.m_bus_core.ApplicationLayerError
abbrev Returned := core.result.Result Usize ParseError
abbrev WriteResult := core.result.Result (Usize × Slice U8) ParseError

def finished (frame : compact.CompactFrame) (writer : WriteResult) (buffer : Slice U8) (outcome : Returned) : Prop :=
  match writer with
  | .Err error => outcome = .Err error
  | .Ok (written, remaining) =>
    if remaining.val.any (fun byte => byte != 0x2F#u8) then outcome = .Err (.InvalidPayload (toStr "compact trailing data"))
    else if buffer.val.length < written.val then outcome = .Err .OutputBufferTooSmall
    else
      let crc := CompactSignature.signature (buffer.val.take written.val)
      if frame.full_frame_crc.bv = crc then outcome = .Ok written
      else match outcome with
        | .Err (.ChecksumMismatch expected actual) => expected = frame.full_frame_crc ∧ actual.bv = crc
        | _ => False

theorem mismatch (frame : compact.CompactFrame) (format : compact.FormatFrame) (output : Slice U8)
    (different : frame.signature ≠ format.signature) :
    frame.expand format output = ok (.Err .FormatSignatureMismatch, output) := by
  simp [compact.CompactFrame.expand, different]

theorem expand_correct (frame : compact.CompactFrame) (format : compact.FormatFrame) (output : Slice U8)
    (writer : WriteResult) (buffer : Slice U8)
    (writes : frame.signature = format.signature → format.signature.bv = CompactSignature.signature format.descriptors.val →
      compact.write_descriptors frame.data format output = ok (writer, buffer)) :
    frame.expand format output ⦃ pair =>
      if frame.signature = format.signature ∧ format.signature.bv = CompactSignature.signature format.descriptors.val then
        pair.2 = buffer ∧ finished frame writer buffer pair.1
      else pair = (.Err .FormatSignatureMismatch, output) ⦄ := by
  by_cases agrees : frame.signature = format.signature
  · unfold compact.CompactFrame.expand
    simp only [agrees, beq_self_eq_true, bne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    apply spec_bind (CompactSignature.signature_correct _)
    intro calculated calcBits
    by_cases signed : format.signature = calculated
    · have expected : format.signature.bv = CompactSignature.signature format.descriptors.val := by rw [signed, calcBits]
      have write := writes agrees expected
      simp only [signed, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        write, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases writer with
      | Err err =>
        simp [finished, calcBits, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, spec_ok]
      | Ok pair =>
        obtain ⟨written, remaining⟩ := pair
        simp +zeta
        apply spec_bind (padding_correct remaining)
        intro invalid check
        cases invalid
        · have valid : remaining.val.any (fun byte => byte != 0x2F#u8) = false := check.symm
          by_cases fits : written.val ≤ buffer.val.length
          · let bytes := Slice.from (buffer.val.take written.val) ((List.length_take_le _ _).trans (fits.trans buffer.property))
            have selected : core.slice.index.SliceIndexRangeToUsizeSlice.get ⟨written⟩ buffer = ok (some bytes) := by
              simp [core.slice.index.SliceIndexRangeToUsizeSlice.get, fits, bytes]
            simp [core.slice.Slice.get, selected]
            apply spec_bind (CompactSignature.signature_correct bytes)
            intro computed crc
            have value : computed.bv = CompactSignature.signature (buffer.val.take written.val) := by simpa [bytes] using crc
            by_cases same : frame.full_frame_crc = computed
            · have ready : frame.full_frame_crc.bv = CompactSignature.signature (buffer.val.take written.val) := by rw [same, value]
              simp [same, finished, valid, Nat.not_lt.mpr fits, calcBits, value, spec_ok]
            · have different : frame.full_frame_crc.bv ≠ CompactSignature.signature (buffer.val.take written.val) :=
                fun h => same ((U16.eq_equiv_bv_eq _ _).mpr (h.trans value.symm))
              have distinct : frame.full_frame_crc.val ≠ computed.val := fun h => same (UScalar.eq_of_val_eq h)
              simp [distinct, finished, valid, Nat.not_lt.mpr fits, calcBits, different, value, spec_ok]
          · simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, fits, finished, valid,
              Nat.lt_of_not_ge fits, calcBits,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, spec_ok]
        · have invalidTail : remaining.val.any (fun byte => byte != 0x2F#u8) = true := check.symm
          simp [finished, invalidTail, calcBits, spec_ok]
    · have wrong : format.signature.bv ≠ CompactSignature.signature format.descriptors.val :=
        fun h => signed ((U16.eq_equiv_bv_eq _ _).mpr (h.trans calcBits.symm))
      simp [signed, wrong, spec_ok]
  · simp [mismatch frame format output agrees, agrees, spec_ok]

private theorem exact_split
    (split : ∀ input : Slice U8, m_bus_application_layer.core.slice.Slice.split_first input
      ⦃ ProductionDib.splitAgrees input.val ⦄) :
    ProductionVifMetadataPath.SplitFirstLaw := by
  intro bytes
  have checked := split bytes
  cases returned : m_bus_application_layer.core.slice.Slice.split_first bytes with
  | vis effect continuation => simp [returned] at checked
  | div => simp [returned] at checked
  | ret outcome =>
    rw [returned, spec_ok] at checked
    cases outcome with
    | none => simp [ProductionDib.splitAgrees] at checked; simp [checked]
    | some pair =>
      obtain ⟨byte, tail⟩ := pair
      change bytes.val = byte :: tail.val at checked
      have exactTail : tail = bytes.drop 1#usize := by
        apply Slice.ext
        simp [checked]
      simp only [checked, List.head?_cons, Option.map_some]
      rw [exactTail]

theorem expand_with_writer (frame : compact.CompactFrame) (format : compact.FormatFrame)
    (output : Slice U8)
    (split : ∀ input : Slice U8, m_bus_application_layer.core.slice.Slice.split_first input
      ⦃ ProductionDib.splitAgrees input.val ⦄)
    (count : ProductionDib.CountLaw) (difLength : ProductionRawHeader.ExactSizeLen)
    (scanVife : ProductionVifWire.StandardScan)
    (ascii : ProductionVifWire.AsciiLaw)
    (vifeLength : ProductionVifWire.ExactSizeLen)
    (emptyDife : ProductionDifeScan.EmptyResidual)
    (copied : ProductionVifMetadataPath.CopiedLaw)
    (vifOption : ProductionVifMetadataPath.OptionTryLaw)
    (candidateOption : ProductionNonmetricRows.OptionBranchLaw)
    (first : ∀ input : Slice U8, m_bus_application_layer.core.slice.Slice.first input = ok input.val.head?)
    (residual : m_bus_application_layer.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
      Usize none = ok none) :
    frame.expand format output ⦃ pair =>
      if frame.signature = format.signature ∧
        format.signature.bv = CompactSignature.signature format.descriptors.val then
        ∃ result, ProductionCompactWriter.WriterRun frame.data ⟨format.descriptors⟩ output
          0#usize result ∧ pair.2 = result.2.2 ∧ finished frame result.1 result.2.2 pair.1
      else pair = (.Err .FormatSignatureMismatch, output) ⦄ := by
  have descriptorStages (input : Slice U8) : ProductionDescriptors.DescriptorStages input := by
    obtain ⟨rawResult, rawRun⟩ := ProductionHeaderExtension.raw_parse_returns
      split count difLength (ProductionVifWire.raw_vif_returns first scanVife ascii vifeLength) input
    refine ⟨rawResult, rawRun, ?_⟩
    cases rawResult with
    | Err error => trivial
    | Ok raw =>
      obtain ⟨metadata, metadataRun⟩ := ProductionProcessedHeader.returns_for split emptyDife raw (by
        intro vib present
        apply ProductionVifHead.metadata_with_head first copied (exact_split split) vifOption candidateOption vib
        intro extension presentExtension
        simpa [presentExtension, ProductionRawHeader.extSize] using
          (ProductionHeaderExtension.raw_extension_bounds input raw rawRun).2 vib present)
      refine ⟨metadata, metadataRun, ?_⟩
      cases metadata with
      | Err error => trivial
      | Ok header => exact ProductionHeaderExtension.raw_size_returns difLength first input raw rawRun
  have sizeReturns (record : compact.FormatRecord) (remaining : Slice U8) :
      ∃ size, (ProductionCompactWriter.coding record).data_size remaining = ok size := by
    have checked := ProductionFieldSize.size_correct (ProductionCompactWriter.coding record) remaining
      (fun _ => ⟨first remaining, residual⟩)
    cases run : (ProductionCompactWriter.coding record).data_size remaining with
    | ret size => exact ⟨size, rfl⟩
    | div => simp [run] at checked
    | vis _ _ => simp [run] at checked
  obtain ⟨result, run, writes⟩ := ProductionCompactWriter.expand_writer_returns
    (fun cursor => ProductionDescriptors.projected_returns cursor (fun _ => descriptorStages cursor.remaining))
    (fun cursor record final returns => (ProductionDescriptors.projected_progress cursor final record returns).2.2)
    sizeReturns frame.data format output
  apply spec_mono (expand_correct frame format output result.1 result.2.2 (fun _ _ => writes))
  intro pair post
  by_cases signaturesAgree : frame.signature = format.signature ∧
      format.signature.bv = CompactSignature.signature format.descriptors.val
  · rw [ite_eq_left signaturesAgree] at post ⊢
    exact ⟨result, run, post⟩
  · rw [ite_eq_right signaturesAgree] at post ⊢
    exact post

#print axioms expand_with_writer

#print axioms mismatch
#print axioms expand_correct

end ProductionExpand
