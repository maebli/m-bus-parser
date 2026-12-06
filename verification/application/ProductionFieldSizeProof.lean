import ProductionFieldSize
import RecordFieldWidth

open Aeneas Aeneas.Std Result WP m_bus_application_layer.data_information

namespace ProductionFieldSize

open RecordFieldWidth (variableSize)

set_option maxHeartbeats 1500000 in
private theorem variable_nonempty (input : Slice U8) (byte : U8)
    (first : m_bus_application_layer.core.slice.Slice.first input = ok (some byte)) :
    DataFieldCoding.data_size .VariableLength input
      ⦃ out => out.map UScalar.val = variableSize byte.val ⦄ := by
  simp [DataFieldCoding.data_size, first,
    m_bus_application_layer.core.option.Option.Insts.CoreOpsTry_traitTry.branch, lift]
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

theorem size_correct (coding : DataFieldCoding) (input : Slice U8)
    (stdlib : coding = .VariableLength →
      m_bus_application_layer.core.slice.Slice.first input = ok input.val.head? ∧
        m_bus_application_layer.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
          Usize none = ok none) :
    coding.data_size input ⦃ out => out.map UScalar.val = declaredSize coding input.val ⦄ := by
  cases coding <;> try solve | simp [DataFieldCoding.data_size, declaredSize, spec_ok]
  case SpecialFunctions code => cases code <;> simp [DataFieldCoding.data_size, declaredSize, spec_ok]
  case VariableLength =>
    obtain ⟨first, residual⟩ := stdlib rfl
    cases wire : input.val with
    | nil =>
      simp [DataFieldCoding.data_size, declaredSize, first,
        m_bus_application_layer.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        residual, wire, spec_ok]
    | cons byte rest =>
      simpa [declaredSize, wire] using variable_nonempty input byte (by simpa [wire] using first)

theorem calendar_widths (input : Slice U8) :
    DataFieldCoding.data_size .DateTypeG input = ok (some 2#usize) ∧
    DataFieldCoding.data_size .DateTimeTypeF input = ok (some 4#usize) ∧
    DataFieldCoding.data_size .DateTimeTypeI input = ok (some 6#usize) ∧
    DataFieldCoding.data_size .DateTimeTypeJ input = ok (some 3#usize) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms size_correct
#print axioms calendar_widths

end ProductionFieldSize
