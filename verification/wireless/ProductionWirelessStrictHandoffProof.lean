import ProductionWirelessWireApplicationProof
import NormalizedFormatABlockLayoutProof

open Aeneas Aeneas.Std Result WP m_bus_parser mbus_data m_bus_parser.wireless_mbus_link_layer
open FormatAValidationMath ProductionFormatABlockLayout
open ProductionWirelessWireApplication ProductionWirelessDispatch

namespace ProductionWirelessStrictHandoff

private theorem crc_match (high low : U8) (crc : BitVec 16)
    (encoded : [high.val, low.val] = crcOctets crc) :
    crc = BitVec.fromBEBytes [high.bv, low.bv] := by
  have representation (hi lo : BitVec 8) : BitVec.fromBEBytes [hi, lo] = hi ++ lo := by
    simp [BitVec.fromBEBytes]
    change lo.setWidth 16 ||| ((hi ||| (0#8 <<< 8)).setWidth 16 <<< 8) = hi ++ lo
    simpa [BitVec.or_comm] using (BitVec.setWidth_append_eq_shiftLeft_setWidth_or
      (w'' := 16) (b := hi) (b' := lo)).symm
  rw [representation]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append_eq_mul_add]
  have upper := congrArg (List.head! : List Nat → Nat) encoded
  have lower := congrArg (fun cells : List Nat => cells[1]!) encoded
  change high.val = crc.toNat / 256 at upper
  change low.val = crc.toNat % 256 at lower
  change crc.toNat = high.val * 256 + low.val
  omega

private theorem widest (bytes : List U8) (width : Nat) (positive : 0 < width)
    (fits : width + 2 ≤ bytes.length)
    (cap : min 16 (bytes.length - 2) = width)
    (valid : checkBlock WirelessCrc.checksum (bytes.take (width + 2)) = some ()) :
    ProductionWirelessChunk.width bytes = width := by
  have enough : 2 ≤ (bytes.take (width + 2)).length := by simp; omega
  have cut : (bytes.take (width + 2)).length - 2 = width := by simp [Nat.min_eq_left fits]
  have digits : ((bytes.take (width + 2)).drop width).map UScalar.val =
      crcOctets (WirelessCrc.checksum (bytes.take width)) := by
    simp only [checkBlock, Nat.not_lt_of_ge enough, ↓reduceIte, cut, List.take_take,
      Nat.min_eq_left (by omega : width ≤ width + 2)] at valid
    split at valid <;> first | assumption | contradiction
  have index1 : width < bytes.length := by omega
  have index2 : width + 1 < bytes.length := by omega
  have two : (bytes.take (width + 2)).drop width = [bytes[width]!, bytes[width + 1]!] := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left fits]
    · intro i left right
      have cases : i = 0 ∨ i = 1 := by simp at right; omega
      rcases cases with rfl | rfl <;> simp [getElem!_pos, index1, index2]
  rw [two] at digits
  have crc := crc_match bytes[width]! bytes[width + 1]! (WirelessCrc.checksum (bytes.take width)) digits
  unfold ProductionWirelessChunk.width
  rw [cap]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : width ≠ 0)
  simp [ProductionWirelessChunk.candidate, crc]

theorem payload_fixed (bytes : List U8) (full last : Nat) (positive : 0 < last) (short : last ≤ 16)
    (size : bytes.length = 18 * full + last + 2)
    (checked : ∀ block ∈ chunks18 bytes, checkBlock WirelessCrc.checksum block = some ()) :
    ProductionWirelessChunk.payload bytes = ((blocks bytes full last).map Prod.fst).flatten := by
  induction full generalizing bytes with
  | zero =>
    have n : bytes ≠ [] := by rintro rfl; simp at size
    have first : bytes.take 18 = bytes := List.take_of_length_le (by omega)
    have exactTake : bytes.take (last + 2) = bytes := List.take_of_length_le (by omega)
    have found : bytes ∈ chunks18 bytes := by
      rw [chunks18]
      simp [n, first]
    have accepted := checked bytes found
    have width := widest bytes last positive (by omega) (by omega) (by simpa [exactTake] using accepted)
    have tail : bytes.drop (last + 2) = [] := List.drop_eq_nil_of_le (by omega)
    rw [ProductionWirelessChunk.payload.eq_1 bytes]
    simp [width, Nat.ne_of_gt positive, tail, ProductionWirelessChunk.payload_empty, blocks]
  | succ full ih =>
    have n : bytes ≠ [] := by rintro rfl; simp at size
    have first : bytes.take 18 ∈ chunks18 bytes := by
      rw [chunks18]
      simp [n]
    have width := widest bytes 16 (by decide) (by omega) (by omega) (checked _ first)
    have leftover : ∀ block ∈ chunks18 (bytes.drop 18), checkBlock WirelessCrc.checksum block = some () := by
      intro block belongs
      apply checked block
      rw [chunks18]
      simp [n, belongs]
    have rest : (bytes.drop 18).length = 18 * full + last + 2 := by simp; omega
    rw [ProductionWirelessChunk.payload.eq_1 bytes]
    simp [width, blocks, ih (bytes.drop 18) rest leftover]

def fixedPayload (wire : List U8) (declared : U8) : List U8 :=
  ((blocks (wire.drop 12) (fullBlocks declared) (finalPayload declared)).map Prod.fst).flatten

private theorem fixed_length (bytes : List U8) (full last : Nat)
    (size : bytes.length = 18 * full + last + 2) :
    (((blocks bytes full last).map Prod.fst).flatten).length = 16 * full + last := by
  induction full generalizing bytes with
  | zero => simp [blocks, Nat.min_eq_left (by omega : last ≤ bytes.length)]
  | succ full ih =>
    have enough : 16 ≤ bytes.length := by omega
    have tail : (bytes.drop 18).length = 18 * full + last + 2 := by simp; omega
    simp [blocks, Nat.min_eq_left enough, ih _ tail]
    omega

theorem normalized_preserves_layout (data : Slice U8) (frame : FormatAFrame)
    (accepted : FormatAFrame.new_strict data = ok (some frame)) :
    ∃ declared : U8, data.val.head? = some declared ∧
      ProductionFormatA.geometry data.val declared ∧
      (fixedPayload data.val declared).length = declared.val - 9 ∧
      ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val =
        data.val.take 10 ++ fixedPayload data.val declared := by
  have geometry := (ProductionWirelessValidator.strict_exact data (some frame)).1 accepted
  obtain ⟨⟨declared, head, shape, _⟩, _, _⟩ := geometry
  have allCrc := (ProductionWirelessValidator.strict_checks_every_crc data frame accepted).2
  have lastPositive : 0 < finalPayload declared := by simp [finalPayload]
  have lastBound : finalPayload declared ≤ 16 := by unfold finalPayload; omega
  have tailSize : (data.val.drop 12).length = 18 * fullBlocks declared + finalPayload declared + 2 := by
    have size := shape.2
    have minimum := shape.1
    simp only [List.length_drop, fullBlocks, finalPayload, ProductionFormatA.wireSize] at *
    omega
  have tailBytes := payload_fixed _ _ _ lastPositive lastBound tailSize allCrc
  have same : ProductionWirelessChunk.payload (data.val.drop 12) = fixedPayload data.val declared := tailBytes
  have length : (fixedPayload data.val declared).length = declared.val - 9 := by
    unfold fixedPayload
    rw [fixed_length _ _ _ tailSize]
    have minimum := shape.1
    unfold fullBlocks finalPayload
    omega
  have size : 10 ≤ data.val.length := by have minimum := shape.1; rw [shape.2]; unfold ProductionFormatA.wireSize; omega
  refine ⟨declared, head, shape, length, ?_⟩
  have header : ((data.val.drop 1).take 9).length = 9 := by simp; omega
  have bound : declared.val < 256 := by scalar_tac
  have minimum := shape.1
  have numeric : (((data.val.drop 1).take 9).length +
      (ProductionWirelessChunk.payload (data.val.drop 12)).length) % 256 = declared.val := by
    rw [header, same, length]
    rw [show 9 + (declared.val - 9) = declared.val by omega, Nat.mod_eq_of_lt bound]
  have octet : U8.ofNatCore ((((data.val.drop 1).take 9).length +
      (ProductionWirelessChunk.payload (data.val.drop 12)).length) % 256)
      (by apply Nat.mod_lt; decide) = declared :=
    UScalar.eq_of_val_eq numeric
  unfold ProductionWirelessStrip.normalizedFrame
  dsimp only
  rw [octet, same]
  cases bytes : data.val with
  | nil => simp [bytes] at head
  | cons fst tail =>
    have first : fst = declared := by simpa [bytes] using head
    simp [first]

private theorem fixed_octet (bytes : List U8) (full last index : Nat)
    (lastBound : last ≤ 16) (size : bytes.length = 18 * full + last + 2)
    (inside : index < 16 * full + last) :
    (((blocks bytes full last).map Prod.fst).flatten)[index]? =
      bytes[(index / 16) * 18 + index % 16]? := by
  induction full generalizing bytes index with
  | zero =>
    have fits : index < last := by omega
    have small : index < 16 := by omega
    simp [blocks, Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small, List.getElem?_take_of_lt fits]
  | succ full ih =>
    have enough : (bytes.take 16).length = 16 := by simp; omega
    simp only [blocks, List.map_cons, List.flatten_cons]
    by_cases first : index < 16
    · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt first,
        Nat.div_eq_of_lt first, Nat.mod_eq_of_lt first, Nat.zero_mul, Nat.zero_add]
    · rw [List.getElem?_append_right (by omega), enough]
      have tail : (bytes.drop 18).length = 18 * full + last + 2 := by simp; omega
      rw [ih _ _ tail (by omega)]
      simp only [List.getElem?_drop]
      congr 1
      omega

theorem payload_offset (wire : List U8) (declared : U8) (index : Nat)
    (shape : ProductionFormatA.geometry wire declared) (inside : index < declared.val - 9) :
    (fixedPayload wire declared)[index]? =
      wire[12 + 18 * (index / 16) + index % 16]? := by
  obtain ⟨minimum, wireSize⟩ := shape
  have tail : (wire.drop 12).length = 18 * fullBlocks declared + finalPayload declared + 2 := by
    simp only [List.length_drop, fullBlocks, finalPayload, ProductionFormatA.wireSize] at *
    omega
  have finalWidth : finalPayload declared ≤ 16 := by unfold finalPayload; omega
  unfold fixedPayload
  rw [fixed_octet _ _ _ _ finalWidth tail (by unfold fullBlocks finalPayload; omega)]
  simp only [List.getElem?_drop]
  congr 1
  omega

private theorem address_prefix (address : List U8) (ci : U8) (suffix : List U8)
    (width : address.length = 8) :
    ProductionWireless.decodeFromWire (address ++ ci :: suffix) =
      ProductionWireless.decodeFromWire (address ++ [ci]) := by
  rcases address with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ |
    ⟨g, _ | ⟨h, _ | ⟨extra, tail⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | rfl | simp at width

theorem public_handoff (data buffer : Slice U8) (validated : FormatAFrame)
    (accepted : FormatAFrame.new_strict data = ok (some validated))
    (capacity : data.val.length ≤ buffer.val.length) :
    ∃ (declared control ci : U8) (address contents : List U8) (wire written : Slice U8)
      (decoded : core.result.Result WirelessFrame FrameError),
      data.val.take 10 = declared :: control :: address ∧
      data.val[12]? = some ci ∧
      fixedPayload data.val declared = ci :: contents ∧
      wire.val = data.val.take 10 ++ ci :: contents ∧
      written.val = wire.val ++ buffer.val.drop wire.val.length ∧
      (∃ checked, ProductionWireless.decodeFromWire (address ++ [ci]) = ok checked ∧
        match checked with
        | .Err error => decoded = .Err error
        | .Ok identity =>
          ∃ frame, decoded = .Ok frame ∧ frame.control_field = control ∧
            frame.function = ProductionWireless.asOption (WiredFrames.supportedFunction control) ∧
            frame.manufacturer_id = identity ∧ frame.data.val = ci :: contents) ∧
      crcFree wire = outcomeWith ProductionRootApplication.assembly (ok decoded) false ∧
      ∀ strict, normalizedApplication data buffer strict =
        outcomeWith ProductionRootApplication.assembly (ok decoded) strict := by
  obtain ⟨declared, head, shape, size, normal⟩ := normalized_preserves_layout data validated accepted
  have nonempty : 0 < (fixedPayload data.val declared).length := by
    rw [size]
    have minimum := shape.1
    omega
  rcases payload : fixedPayload data.val declared with _ | ⟨ci, contents⟩
  · simp [payload] at nonempty
  have headCi : data.val[12]? = some ci := by
    have first := payload_offset data.val declared 0 shape (by omega)
    simpa [payload] using first.symm
  have headerSize : (data.val.take 10).length = 10 := by
    have size := shape.2
    unfold ProductionFormatA.wireSize at size
    simp
    omega
  rcases wireHeader : data.val.take 10 with _ | ⟨length, _ | ⟨control, address⟩⟩
  · simp [wireHeader] at headerSize
  · simp [wireHeader] at headerSize
  have exactHead : length = declared := by
    have first := congrArg List.head? wireHeader
    cases bytes : data.val <;> simp_all
  subst length
  have addressWidth : address.length = 8 := by
    simpa [wireHeader] using headerSize
  obtain ⟨wire, written, decoded, bytes, suffix, agrees, compatible, application⟩ :=
    ProductionWirelessWireApplication.accepted_format_a_from_wire data buffer validated accepted capacity
  rw [normal, payload] at bytes
  refine ⟨declared, control, ci, address, contents, wire, written, decoded, rfl, headCi, payload,
    by simpa only [wireHeader] using bytes, suffix, ?_, compatible, application⟩
  have handoff : wire.val = declared :: control :: (address ++ ci :: contents) := by simp [bytes, wireHeader]
  have correctLength : declared.val + 1 = wire.val.length := by
    have minimum := shape.1
    simp only [handoff, List.length_cons, List.length_append, addressWidth]
    rw [payload] at size
    simp only [List.length_cons] at size
    omega
  unfold ProductionWireless.frameOutcome at agrees
  rw [handoff] at agrees
  obtain ⟨checked, decodedAddress, reconciled⟩ := agrees
  rw [address_prefix address ci contents addressWidth] at decodedAddress
  refine ⟨checked, decodedAddress, ?_⟩
  cases checked with
  | Err error => exact reconciled
  | Ok identity =>
    have tailFits : (wire.val.drop 10).length ≤ wire.val.length - 10 := by simp
    simp only [ProductionWireless.afterAddress, correctLength, ↓reduceIte, Bool.false_eq_true,
      ← handoff, List.take_of_length_le tailFits] at reconciled
    cases decoded with
    | Err _ => contradiction
    | Ok frame =>
      obtain ⟨controlField, functionDecoded, manufacturer, body⟩ := reconciled
      have dropped : wire.val.drop 10 = ci :: contents := by
        rw [handoff]
        change (address ++ ci :: contents).drop 8 = _
        rw [← addressWidth, List.drop_left]
      refine ⟨frame, rfl, controlField, functionDecoded, manufacturer, ?_⟩
      exact body.trans dropped

theorem physical_not_raw (data : Slice U8) (validated : FormatAFrame) (mode : Bool)
    (accepted : FormatAFrame.new_strict data = ok (some validated)) (frame : WirelessFrame) :
    ¬ProductionWireless.frameOutcome data mode (.Ok frame) := by
  intro decoded
  obtain ⟨⟨declared, head, shape, _⟩, _, _⟩ :=
    (ProductionWirelessValidator.strict_exact data (some validated)).1 accepted
  have longer : declared.val + 1 < data.val.length := by
    rw [shape.2]
    unfold ProductionFormatA.wireSize
    omega
  rcases wire : data.val with _ | ⟨length, _ | ⟨control, tail⟩⟩
  · simp [wire] at head
  · have same : length = declared := by simpa [wire] using head
    simp [wire] at longer
  · have same : length = declared := by simpa [wire] using head
    subst length
    unfold ProductionWireless.frameOutcome at decoded
    rw [wire] at decoded
    obtain ⟨checked, _, agrees⟩ := decoded
    cases checked with
    | Err _ => contradiction
    | Ok identity =>
      simp [ProductionWireless.afterAddress, Nat.ne_of_lt longer] at agrees

theorem public_raw_rejects_physical (data : Slice U8) (frame : FormatAFrame)
    (accepted : FormatAFrame.new_strict data = ok (some frame)) :
    ∃ error, legacy data = ok (.Err (.WirelessFrameError error)) ∧
      ProductionWirelessDispatch.strict data = ok (.Err (.WirelessFrameError error)) := by
  obtain ⟨decoded, agrees, compatible, strict⟩ := ProductionWirelessWireApplication.public_raw data
  cases decoded with
  | Err error =>
    exact ⟨error, by simpa [outcomeWith] using compatible, by simpa [outcomeWith] using strict⟩
  | Ok normalized =>
    exact (physical_not_raw data frame true accepted normalized agrees).elim

#print axioms public_raw_rejects_physical

#print axioms public_handoff
#print axioms physical_not_raw

#print axioms payload_offset

#print axioms normalized_preserves_layout

end ProductionWirelessStrictHandoff
