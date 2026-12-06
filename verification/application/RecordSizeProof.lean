import RecordSize
import RecordFieldWidth

open Aeneas Aeneas.Std Result WP m_bus_application_layer.data_information

namespace RecordSize

open RecordFieldWidth (variableSize)

set_option maxHeartbeats 1500000 in
private theorem variable_nonempty (input : Slice U8) (byte : U8) (tail : List U8)
    (wire : input.val = byte :: tail) :
    DataFieldCoding.data_size .VariableLength input
      ⦃ out => out.map UScalar.val = variableSize byte.val ⦄ := by
  simp [DataFieldCoding.data_size, core.slice.Slice.is_empty, Slice.index_usize, wire, lift]
  have widen (x : U8) : (UScalar.cast .Usize x).val = x.val := by
    simp [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have small : x.val < 256 := by scalar_tac
    rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> omega
  have literal245 : (245#8#uscalar : U8).val = 245 := rfl
  have literal246 : (246#8#uscalar : U8).val = 246 := rfl
  split_ifs <;> try omega
  all_goals try split
  all_goals repeat' step
  all_goals simp_all [spec_ok, variableSize, UScalar.eq_equiv]
  all_goals split_ifs
  all_goals try simp_all
  all_goals omega

def declaredSize (coding : DataFieldCoding) (wire : List U8) : Option Nat :=
  match coding with
  | .NoData | .SelectionForReadout | .SpecialFunctions .IdleFiller | .SpecialFunctions .GlobalReadoutRequest => some 0
  | .Integer8Bit | .BCD2Digit => some 1
  | .Integer16Bit | .BCD4Digit | .DateTypeG => some 2
  | .Integer24Bit | .BCD6Digit | .DateTimeTypeJ => some 3
  | .Integer32Bit | .Real32Bit | .BCD8Digit | .DateTimeTypeF => some 4
  | .Integer48Bit | .BCDDigit12 | .DateTimeTypeI => some 6
  | .Integer64Bit => some 8
  | .VariableLength => wire.head?.bind (fun byte => variableSize byte.val)
  | .SpecialFunctions .ManufacturerSpecific | .SpecialFunctions .MoreRecordsFollow => some wire.length
  | .SpecialFunctions .Reserved => none

theorem size_correct (coding : DataFieldCoding) (input : Slice U8) :
    coding.data_size input ⦃ out => out.map UScalar.val = declaredSize coding input.val ⦄ := by
  cases coding <;> try solve | simp [DataFieldCoding.data_size, declaredSize, spec_ok]
  case SpecialFunctions code => cases code <;> simp [DataFieldCoding.data_size, declaredSize, spec_ok]
  case VariableLength =>
    cases wire : input.val with
    | nil => simp [DataFieldCoding.data_size, declaredSize, core.slice.Slice.is_empty, wire, spec_ok]
    | cons byte rest => simpa [declaredSize, wire] using variable_nonempty input byte rest wire

theorem variable_bounds (input : Slice U8) :
    DataFieldCoding.data_size .VariableLength input ⦃ out =>
      ∀ size, out = some size → 1 ≤ size.val ∧ size.val ≤ 192 ⦄ := by
  apply spec_mono (size_correct .VariableLength input)
  rintro _ agreement size rfl
  cases bytes : input.val with
  | nil => simp [declaredSize, bytes] at agreement
  | cons byte rest =>
    simp [declaredSize, bytes, variableSize] at agreement
    split_ifs at agreement <;> simp_all <;> omega

#print axioms size_correct
#print axioms variable_bounds

end RecordSize
