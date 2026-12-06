import ProductVif
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.value_information m_bus_application_layer.data_information

namespace ProductVifProof

abbrev classify := ValueInformationCoding.Insts.CoreConvertFromShared0ValueInformationField.from

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private def readoutFamily : ValueInformationCoding := by
  first | exact .AnyValueInformationField | exact .ManufacturerSpecific

def family (raw : Nat) : ValueInformationCoding :=
  if raw = 0xFB then .AlternateVIFExtension else
    match raw % 128 with
    | 0x7C => .PlainText
    | 0x7D => .MainVIFExtension
    | 0x7E => readoutFamily
    | 0x7F => .ManufacturerSpecific
    | _ => .Primary

theorem family_exact (byte : U8) : classify ⟨byte⟩ = ok (family byte.val) := by
  obtain ⟨⟨raw⟩⟩ := byte
  change Fin 256 at raw
  fin_cases raw <;> rfl

theorem extension_exact (byte : U8) :
    ValueInformationField.has_extension ⟨byte⟩ = ok (decide (128 ≤ byte.val)) := by
  obtain ⟨⟨raw⟩⟩ := byte
  change Fin 256 at raw
  fin_cases raw <;> simp only [ValueInformationField.has_extension, lift, bind_ok] <;> rfl

theorem plaintext_exact (byte : U8) :
    ValueInformationField.value_information_contains_ascii ⟨byte⟩ = ok (decide (byte.val % 128 = 0x7C)) := by
  obtain ⟨⟨raw⟩⟩ := byte
  change Fin 256 at raw
  fin_cases raw <;> rfl

def calendarCoding (code : Nat) (coding : DataFieldCoding) : DataFieldCoding :=
  if code % 128 = 0x6C then .DateTypeG
  else if code % 128 = 0x6D then
    match coding with
    | .VariableLength => .VariableLength
    | .Integer24Bit => .DateTimeTypeJ
    | .Integer48Bit => .DateTimeTypeI
    | _ => .DateTimeTypeF
  else coding

theorem calendar_coding_exact (byte : U8) (coding : DataFieldCoding) :
    data_record.date_time_coding byte coding = ok (calendarCoding byte.val coding) := by
  unfold data_record.date_time_coding calendarCoding
  simp only [lift, bind_ok]
  have mask : (byte &&& 127#u8).val = byte.val % 128 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod byte.val 7
  rw [← mask]
  split
  · rename_i _ matched
    rw [matched]
    rfl
  · rename_i _ matched
    rw [matched]
    change _ = ok (if (109 : Nat) = 108 then _ else if (109 : Nat) = 109 then _ else _)
    cases coding <;> simp [DataFieldCoding.Insts.CoreCmpPartialEqDataFieldCoding.eq,
      DataFieldCoding.read_discriminant]
  · rename_i masked noDate noTime
    have noDateVal : (byte &&& 127#u8).val ≠ 108 := fun eq => noDate (UScalar.eq_of_val_eq eq)
    have noTimeVal : (byte &&& 127#u8).val ≠ 109 := fun eq => noTime (UScalar.eq_of_val_eq eq)
    rw [ite_eq_right noDateVal, ite_eq_right noTimeVal]

theorem calendar_is_primary (byte : U8)
    (calendar : byte.val % 128 = 0x6C ∨ byte.val % 128 = 0x6D) :
    classify ⟨byte⟩ = ok .Primary := by
  rw [family_exact]
  have notAlternate : byte.val ≠ 0xFB := by
    intro value
    rcases calendar with date | time <;> simp [value] at *
  unfold family
  rcases calendar with date | time <;> simp_all

#print axioms family_exact
#print axioms extension_exact
#print axioms plaintext_exact
#print axioms calendar_coding_exact
#print axioms calendar_is_primary

end ProductVifProof
