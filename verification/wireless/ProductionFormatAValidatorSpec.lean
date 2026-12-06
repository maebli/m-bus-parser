import ProductionFormatABlockLayoutProof
import ProductionFormatACrcProof

open Aeneas Aeneas.Std Result WP wireless_mbus_link_layer ProductionFormatABlockLayout

namespace ProductionFormatAValidatorSpec

open FormatAValidationMath

def blockCrcsMatch (checksum : Checksum) (bytes : List U8) (declared : U8) : Prop :=
  matchesCrc checksum (bytes.take 10) ((bytes.drop 10).take 2) ∧
  ∀ block ∈ blocks (bytes.drop 12) (fullBlocks declared) (finalPayload declared),
    matchesCrc checksum block.1 block.2

private theorem checkBlock_eq (checksum : Checksum) (payload crc : List U8)
    (twoOctets : crc.length = 2) :
    checkBlock checksum (payload ++ crc) = some () ↔ matchesCrc checksum payload crc := by
  simp [checkBlock, matchesCrc, twoOctets]

private theorem checkBlocks_eq (checksum : Checksum) (pieces : List (List U8 × List U8))
    (twoOctets : ∀ piece ∈ pieces, piece.2.length = 2) :
    checkBlocks checksum (pieces.map (fun block => block.1 ++ block.2)) = some () ↔
      ∀ piece ∈ pieces, matchesCrc checksum piece.1 piece.2 := by
  induction pieces with
  | nil => simp [checkBlocks]
  | cons piece rest ih =>
    have current := checkBlock_eq checksum piece.1 piece.2 (twoOctets piece (by simp))
    have remaining := ih (fun piece membership => twoOctets piece (by simp [membership]))
    cases checked : checkBlock checksum (piece.1 ++ piece.2)
    · simp [checked, checkBlocks, ← current]
    · simpa [checked, checkBlocks, ← current] using remaining

theorem layout_validates_exactly (checksum : Checksum) (bytes : List U8) (declared : U8)
    (eligible : ProductionFormatA.geometry bytes declared) :
    validateEligible checksum bytes = some () ↔ blockCrcsMatch checksum bytes declared := by
  let pieces := blocks (bytes.drop 12) (fullBlocks declared) (finalPayload declared)
  have ⟨_, _, _, _, headerCrcSize, chunks, _, crcWidths⟩ := geometry_layout bytes declared eligible
  have headerPartition : bytes.take 12 = bytes.take 10 ++ (bytes.drop 10).take 2 := by
    rw [List.take_drop]
    simpa [List.take_take] using (List.take_append_drop 10 (bytes.take 12)).symm
  have sizes (piece : List U8 × List U8) (membership : piece ∈ pieces) : piece.2.length = 2 := by
    have width : piece.2.length ∈ pieces.map (fun block => block.2.length) := List.mem_map.mpr ⟨piece, membership, rfl⟩
    rw [crcWidths] at width
    exact List.eq_of_mem_replicate width
  have first := checkBlock_eq checksum (bytes.take 10) ((bytes.drop 10).take 2) headerCrcSize
  have rest := checkBlocks_eq checksum pieces sizes
  unfold validateEligible blockCrcsMatch
  rw [headerPartition, chunks]
  cases checked : checkBlock checksum (bytes.take 10 ++ (bytes.drop 10).take 2)
  · simp [checked, ← first]
  · simpa [checked, ← first] using rest

def accepted (checksum : Checksum) (bytes : List U8) : Prop :=
  ∃ declared, bytes.head? = some declared ∧ ProductionFormatA.geometry bytes declared ∧
    blockCrcsMatch checksum bytes declared

def refinesEligible (checksum : Checksum) (data : Slice U8) : Prop :=
  ∀ declared, data.val.head? = some declared → ProductionFormatA.geometry data.val declared →
    validate_format_a_header data = ok (validateEligible checksum data.val)

theorem strict_exact_if_refines (checksum : Checksum) (data : Slice U8) (output : Option FormatAFrame)
    (first : wireless_mbus_link_layer.core.slice.Slice.first data = ok data.val.head?)
    (residual :
      wireless_mbus_link_layer.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
        FormatAFrame none = ok none)
    (refines : refinesEligible checksum data) :
    FormatAFrame.new_strict data = ok output ↔
      match output with
      | none => ¬ accepted checksum data.val
      | some frame => accepted checksum data.val ∧ frame.data = data ∧
          frame.length.val = data.val[0]!.val + 1 := by
  have validation :
      (∃ declared, data.val.head? = some declared ∧ ProductionFormatA.geometry data.val declared) →
        validate_format_a_header data = ok (validateEligible checksum data.val) :=
    fun ⟨declared, head, shape⟩ => refines declared head shape
  have admitted : ProductionFormatA.accepted data.val (validateEligible checksum data.val) ↔
      accepted checksum data.val := by
    constructor
    · rintro ⟨declared, head, shape, checked⟩
      exact ⟨declared, head, shape, (layout_validates_exactly checksum data.val declared shape).mp checked⟩
    · rintro ⟨declared, head, shape, checked⟩
      exact ⟨declared, head, shape, (layout_validates_exactly checksum data.val declared shape).mpr checked⟩
  rw [ProductionFormatA.strict_exact data _ output first residual validation]
  cases output <;> simp [ProductionFormatA.agrees, admitted]

theorem strict_en13757_exact_if_refines (data : Slice U8) (output : Option FormatAFrame)
    (first : wireless_mbus_link_layer.core.slice.Slice.first data = ok data.val.head?)
    (residual :
      wireless_mbus_link_layer.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
        FormatAFrame none = ok none)
    (refines : refinesEligible WirelessCrc.checksum data) :
    FormatAFrame.new_strict data = ok output ↔
      match output with
      | none => ¬ accepted WirelessCrc.checksum data.val
      | some frame => accepted WirelessCrc.checksum data.val ∧ frame.data = data ∧
          frame.length.val = data.val[0]!.val + 1 :=
  strict_exact_if_refines WirelessCrc.checksum data output first residual refines

#print axioms layout_validates_exactly
#print axioms strict_en13757_exact_if_refines

end ProductionFormatAValidatorSpec
