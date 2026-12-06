import PlaintextVifeProof
import RecordValueExtensions
import RecordHeaderSizeProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.value_information

namespace PlaintextVifBlock

def agrees (vif : U8) (expected : Except DataInformationError (Option (List U8) × List U8)) :
    core.result.Result ValueInformationBlock DataInformationError → Prop
  | .Err error => expected = .error error
  | .Ok block => ∃ plaintext,
    block.value_information.data = vif ∧ block.plaintext_vife = some plaintext ∧
      expected = .ok (block.value_information_extension.map (fun extension => extension.val), plaintext.val)

theorem plainExt : ValueInformationField.has_extension ⟨124#u8⟩ = ok false := by
  simp [ValueInformationField.has_extension, lift]
  decide

theorem combinedExt : ValueInformationField.has_extension ⟨252#u8⟩ = ok true := by
  simp [ValueInformationField.has_extension, lift]

noncomputable def parse (data : Slice U8) : Result (core.result.Result ValueInformationBlock DataInformationError) := ValueInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from data

def extensionLength (extensions : Option (List U8)) : Nat :=
  (extensions.map List.length).getD 0

theorem plaintext_length (input plaintext : List U8)
    (parsed : PlaintextVife.expected input = .ok plaintext) :
    plaintext.length ≤ input.length ∧
      1 + (plaintext.head?.map UScalar.val).getD 0 = plaintext.length := by
  cases input with
  | nil => simp [PlaintextVife.expected] at parsed
  | cons count tail =>
    by_cases oversized : 9 < count.val
    · simp [PlaintextVife.expected, oversized] at parsed
    by_cases truncated : tail.length < count.val
    · simp [PlaintextVife.expected, oversized, truncated] at parsed
    cases clean : PlaintextVife.asciiBytes (tail.take count.val) with
    | false => simp [PlaintextVife.expected, oversized, truncated, clean] at parsed
    | true =>
      have bytes : count :: tail.take count.val = plaintext := by
        simpa [PlaintextVife.expected, oversized, truncated, clean] using parsed
      simp [← bytes, Nat.add_comm,
        Nat.le_of_not_gt truncated]

theorem header_size_le_of_expected (vif : U8) (tail : List U8) (block : ValueInformationBlock)
    (prediction : Except DataInformationError (Option (List U8) × List U8))
    (parsed : agrees vif prediction (.Ok block))
    (bounded : ∀ extensions plaintext, prediction = .ok (extensions, plaintext) →
      extensionLength extensions + plaintext.length ≤ tail.length ∧
        1 + (plaintext.head?.map UScalar.val).getD 0 = plaintext.length) :
    RecordHeaderSize.vifSize block ≤ tail.length + 1 := by
  obtain ⟨plaintext, _, foundText, foundBytes⟩ := parsed
  obtain ⟨fits, textSize⟩ := bounded _ _ foundBytes
  cases extensions : block.value_information_extension <;>
    simp [extensionLength, extensions] at fits <;>
    simp [RecordHeaderSize.vifSize, RecordHeaderSize.textSize, foundText, extensions, textSize] <;>
    omega

end PlaintextVifBlock
