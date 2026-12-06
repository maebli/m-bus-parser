import ProductionFormatAProof
import FormatAValidationMath

open Aeneas Aeneas.Std Result WP wireless_mbus_link_layer

namespace ProductionFormatABlockLayout

open FormatAValidationMath

def blocks (bytes : List U8) : Nat → Nat → List (List U8 × List U8)
  | 0, last => [(bytes.take last, (bytes.drop last).take 2)]
  | full + 1, last =>
    (bytes.take 16, (bytes.drop 16).take 2) :: blocks (bytes.drop 18) full last

private theorem join_block (bytes : List U8) (length : Nat) :
    bytes.take length ++ (bytes.drop length).take 2 = bytes.take (length + 2) := by
  have smaller : min length (length + 2) = length := Nat.min_eq_left (by omega)
  calc
    bytes.take length ++ (bytes.drop length).take 2 =
        (bytes.take (length + 2)).take length ++ (bytes.take (length + 2)).drop length := by
      rw [List.take_take, smaller, List.take_drop]
    _ = bytes.take (length + 2) := List.take_append_drop _ _

theorem layout (bytes : List U8) (full last : Nat) (positive : 0 < last) (short : last ≤ 16)
    (size : bytes.length = 18 * full + last + 2) :
    chunks18 bytes = (blocks bytes full last).map (fun block => block.1 ++ block.2) ∧
    (blocks bytes full last).map (fun block => block.1.length) = List.replicate full 16 ++ [last] ∧
    (blocks bytes full last).map (fun block => block.2.length) = List.replicate (full + 1) 2 ∧
    (chunks18 bytes).flatten = bytes := by
  induction full generalizing bytes with
  | zero =>
    have nonempty : bytes ≠ [] := by
      intro empty
      simp [empty] at size
    have whole : bytes.length ≤ 18 := by omega
    have take : bytes.take 18 = bytes := List.take_of_length_le whole
    have tail : bytes.drop 18 = [] := List.drop_eq_nil_of_le whole
    have exactTake : bytes.take (last + 2) = bytes := List.take_of_length_le (by omega)
    rw [chunks18]
    simp [nonempty, take, tail, chunks18, blocks, join_block, exactTake, size]
  | succ full ih =>
    have nonempty : bytes ≠ [] := by
      intro empty
      simp [empty] at size
    have restSize : (bytes.drop 18).length = 18 * full + last + 2 := by
      simp
      omega
    obtain ⟨chunks, payload, crc, partition⟩ := ih (bytes.drop 18) restSize
    have take : (bytes.take 16).length = 16 := by simp; omega
    have suffix : ((bytes.drop 16).take 2).length = 2 := by simp; omega
    rw [chunks] at partition
    rw [chunks18]
    simp [nonempty, blocks, join_block, chunks, payload, crc, take, suffix, List.replicate_succ,
      partition]

theorem nth_block (bytes : List U8) (full last i : Nat) (valid : i ≤ full) :
    let start := 18 * i
    let width := if i < full then 16 else last
    (blocks bytes full last)[i]? = some
      ((bytes.drop start).take width, (bytes.drop (start + width)).take 2) := by
  dsimp only
  induction full generalizing bytes i with
  | zero =>
    have first : i = 0 := by omega
    subst i
    simp [blocks]
  | succ full ih =>
    cases i with
    | zero => simp [blocks]
    | succ i =>
      have rest := ih (bytes.drop 18) i (by omega)
      simpa [blocks, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using rest

def fullBlocks (declared : U8) : Nat := (declared.val - 10) / 16

def finalPayload (declared : U8) : Nat := (declared.val - 10) % 16 + 1

theorem wire_block_offsets (bytes : List U8) (declared : U8) (i : Nat)
    (valid : i ≤ fullBlocks declared) :
    let start := 12 + 18 * i
    let width := if i < fullBlocks declared then 16 else finalPayload declared
    (blocks (bytes.drop 12) (fullBlocks declared) (finalPayload declared))[i]? =
      some ((bytes.drop start).take width, (bytes.drop (start + width)).take 2) := by
  simpa [Nat.add_assoc] using
    nth_block (bytes.drop 12) (fullBlocks declared) (finalPayload declared) i valid

def GeometryLayout (bytes : List U8) (declared : U8) : Prop :=
    let full := fullBlocks declared
    let last := finalPayload declared
    let tail := bytes.drop 12
    let pieces := blocks tail full last
    0 < last ∧ last ≤ 16 ∧
    bytes = bytes.take 10 ++ (bytes.drop 10).take 2 ++ (chunks18 tail).flatten ∧
    (bytes.take 10).length = 10 ∧ ((bytes.drop 10).take 2).length = 2 ∧
    chunks18 tail = pieces.map (fun block => block.1 ++ block.2) ∧
    pieces.map (fun block => block.1.length) = List.replicate full 16 ++ [last] ∧
    pieces.map (fun block => block.2.length) = List.replicate (full + 1) 2

theorem geometry_layout (bytes : List U8) (declared : U8)
    (geometry : ProductionFormatA.geometry bytes declared) : GeometryLayout bytes declared := by
  rcases geometry with ⟨minimum, wireSize⟩
  unfold GeometryLayout
  dsimp only
  unfold ProductionFormatA.wireSize at wireSize
  have lastPositive : 0 < finalPayload declared := by simp [finalPayload]
  have lastBound : finalPayload declared ≤ 16 := by
    unfold finalPayload
    omega
  have tailSize : (bytes.drop 12).length = 18 * fullBlocks declared + finalPayload declared + 2 := by
    simp only [List.length_drop, fullBlocks, finalPayload]
    omega
  obtain ⟨chunks, payload, crc, partition⟩ :=
    layout (bytes.drop 12) (fullBlocks declared) (finalPayload declared) lastPositive lastBound tailSize
  refine ⟨lastPositive, lastBound, ?_, ?_, ?_, chunks, payload, crc⟩
  · rw [partition, join_block, List.take_append_drop]
  · simp; omega
  · simp; omega

theorem returned_layout (data : Slice U8) (validation : Option Unit) (frame : FormatAFrame)
    (first : wireless_mbus_link_layer.core.slice.Slice.first data = ok data.val.head?)
    (residual :
      wireless_mbus_link_layer.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
        FormatAFrame none = ok none)
    (validate : (∃ declared, data.val.head? = some declared ∧ ProductionFormatA.geometry data.val declared) →
      validate_format_a_header data = ok validation)
    (returned : FormatAFrame.new_strict data = ok (some frame)) :
    ∃ declared, frame.data.val.head? = some declared ∧ GeometryLayout frame.data.val declared := by
  have matched := (ProductionFormatA.strict_exact data validation (some frame) first residual validate).mp returned
  obtain ⟨⟨declared, head, shape, _⟩, sameData, _⟩ := matched
  exact ⟨declared, sameData ▸ head, sameData ▸ geometry_layout data.val declared shape⟩

#print axioms layout
#print axioms wire_block_offsets
#print axioms geometry_layout
#print axioms returned_layout

end ProductionFormatABlockLayout
