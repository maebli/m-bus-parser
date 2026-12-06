import OmsCiProfile
import ControlCodeProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer

namespace OmsCiTable

def recognized (byte : U8) : Bool :=
  match TransportDirection.decode byte with
  | .Ok _ => true
  | .Err _ => false

theorem recognized_by_rust (byte : U8) :
    (∃ ci, ControlInformation.from byte = ok (.Ok ci)) ↔ recognized byte = true := by
  rw [TransportDirection.decode_correct]
  cases decoded : TransportDirection.decode byte <;> simp [recognized, decoded]

private def asByte (code : Nat) : U8 :=
  U8.ofNatCore (code % 256) (by exact Nat.mod_lt _ (by decide))

private theorem asByte_val (byte : U8) : asByte byte.val = byte := by
  have fits : byte.val < 256 := by scalar_tac
  apply UScalar.eq_of_val_eq
  simp [asByte, U8.ofNatCore_val_eq, Nat.mod_eq_of_lt fits]

def missing (profile : Profile) : List Nat :=
  (List.range 256).filter (fun code => applicable profile code && !recognized (asByte code))

def recognizedApplicable (profile : Profile) : List Nat :=
  (List.range 256).filter (fun code => applicable profile code && recognized (asByte code))

def recognizedOutsideTable : List Nat :=
  (List.range 256).filter (fun code => !table1.contains code && recognized (asByte code))

def recognizedButExcluded (profile : Profile) : List Nat :=
  (List.range 256).filter (fun code => (excluded profile).contains code && recognized (asByte code))

theorem mem_missing (profile : Profile) (byte : U8) :
    byte.val ∈ missing profile ↔ applicable profile byte.val = true ∧
      ¬ ∃ ci, ControlInformation.from byte = ok (.Ok ci) := by
  have fits : byte.val < 256 := by scalar_tac
  simp [missing, fits, asByte_val, recognized_by_rust]

theorem mem_recognized_applicable (profile : Profile) (byte : U8) :
    byte.val ∈ recognizedApplicable profile ↔ applicable profile byte.val = true ∧
      ∃ ci, ControlInformation.from byte = ok (.Ok ci) := by
  have fits : byte.val < 256 := by scalar_tac
  simp [recognizedApplicable, fits, asByte_val, recognized_by_rust]

theorem mem_recognized_outside_table (byte : U8) :
    byte.val ∈ recognizedOutsideTable ↔ byte.val ∉ table1 ∧
      ∃ ci, ControlInformation.from byte = ok (.Ok ci) := by
  have fits : byte.val < 256 := by scalar_tac
  simp [recognizedOutsideTable, fits, asByte_val, recognized_by_rust]

theorem mem_recognized_but_excluded (profile : Profile) (byte : U8) :
    byte.val ∈ recognizedButExcluded profile ↔ byte.val ∈ excluded profile ∧
      ∃ ci, ControlInformation.from byte = ok (.Ok ci) := by
  have fits : byte.val < 256 := by scalar_tac
  simp [recognizedButExcluded, fits, asByte_val, recognized_by_rust]

theorem wired_missing : missing .wired =
    [0x53, 0x55, 0x5F, 0x66, 0x67, 0x68, 0x9E, 0x9F, 0xC0, 0xC1, 0xC2, 0xC3,
   0xC4, 0xC5] := by decide

theorem wireless_mode_c_missing : missing .wirelessModeC =
    [0x53, 0x55, 0x5F, 0x67, 0x68, 0x87, 0x88, 0x9E, 0x9F, 0xC0, 0xC1, 0xC2,
   0xC3, 0xC4, 0xC5] := by decide

theorem recognized_outside_table : recognizedOutsideTable =
    [0x5C, 0x69, 0x6A, 0x6B, 0x73, 0x76, 0x77, 0x78, 0x79, 0x7B, 0x81, 0x83,
   0x84, 0x85, 0x89, 0x8D, 0x91, 0x94, 0x95, 0x96, 0x97, 0xA0, 0xA1, 0xA2,
   0xA3, 0xA4, 0xA5, 0xA6, 0xA7, 0xA8, 0xA9, 0xAA, 0xAB, 0xAC, 0xAD, 0xAE,
   0xAF, 0xB1, 0xB2, 0xB3, 0xB4, 0xB6, 0xB9, 0xBA, 0xBC] := by decide

theorem wired_recognized_but_excluded : recognizedButExcluded .wired =
    [0x5A, 0x61, 0x65, 0x7A, 0x82, 0x8C, 0x8E, 0x92, 0x93] := by decide

theorem wireless_mode_c_recognized_but_excluded : recognizedButExcluded .wirelessModeC =
    [0x50, 0x51, 0x52, 0x54, 0x5A, 0x61, 0x65, 0x70, 0x71, 0x92, 0x93, 0xB8,
   0xBB, 0xBD, 0xBE, 0xBF] := by decide

theorem annexP_wired_short_response :
    0x7A ∈ table1 ∧ 0x7A ∉ footnoteE ∧ applicable .wired 0x7A = false ∧
      applicable .wirelessModeC 0x7A = true ∧ recognized 0x7A#u8 = true := by
  decide

theorem counts :
    table1.length = 60 ∧
      ((List.range 256).filter (fun code => recognized (asByte code))).length = 83 ∧
      (table1.filter (applicable .wired)).length = 43 ∧
      (table1.filter (applicable .wirelessModeC)).length = 37 ∧
      (recognizedApplicable .wired).length = 29 ∧ (missing .wired).length = 14 ∧
      (recognizedApplicable .wirelessModeC).length = 22 ∧ (missing .wirelessModeC).length = 15 := by
  decide

#print axioms recognized_by_rust
#print axioms mem_missing
#print axioms mem_recognized_applicable
#print axioms mem_recognized_outside_table
#print axioms mem_recognized_but_excluded
#print axioms annexP_wired_short_response
#print axioms counts

end OmsCiTable
