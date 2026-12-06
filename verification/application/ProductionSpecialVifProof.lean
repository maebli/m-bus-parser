import RowInfoOnWire
import VifMetadataOnFormat

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.value_information m_bus_application_layer.data_information
open ProductionPrimaryVif

namespace ProductionSpecialVif

def specialLabel : Nat → Option ValueLabel
  | 124 => some .PlainText
  | 126 => some .AnyValueInformationField
  | 127 => some .ManufacturerSpecific
  | _ => none

private def labeled (label : ValueLabel) : VifInfo :=
  { VifInfo.EMPTY with labels := Array.to_slice (Array.make 1#usize [label]) }

private theorem from_label (byte : U8) (first second : Option U8) (label : ValueLabel)
    (head : head_vif_info ⟨byte⟩ first second = ok (.Ok (labeled label))) :
    head_vif_info ⟨byte⟩ first second = ok (.Ok (rowInfo ([label], [], 0))) := by
  rw [head]
  congr 2
  apply rowInfo_eq <;> simp [labeled, VifInfo.EMPTY, Std.Array.empty, Array.val_to_slice, Array.make_val]

theorem head_eq_expected (byte : U8) (first second : Option U8) (label : ValueLabel)
    (assigned : specialLabel (byte.val % 128) = some label) :
    head_vif_info ⟨byte⟩ first second = ok (.Ok (rowInfo ([label], [], 0))) := by
  have bounds : byte.val < 256 := by scalar_tac
  have oneOf : (byte.val % 128 = 124 ∧ label = .PlainText) ∨
      (byte.val % 128 = 126 ∧ label = .AnyValueInformationField) ∨
      (byte.val % 128 = 127 ∧ label = .ManufacturerSpecific) := by
    unfold specialLabel at assigned
    split at assigned <;> simp_all
  rcases oneOf with ⟨code, rfl⟩ | ⟨code, rfl⟩ | ⟨code, rfl⟩
  all_goals
    first
    | have pair : byte = 124#u8 ∨ byte = 252#u8 := by
        simp only [UScalar.eq_equiv]; change byte.val = 124 ∨ byte.val = 252; omega
    | have pair : byte = 126#u8 ∨ byte = 254#u8 := by
        simp only [UScalar.eq_equiv]; change byte.val = 126 ∨ byte.val = 254; omega
    | have pair : byte = 127#u8 ∨ byte = 255#u8 := by
        simp only [UScalar.eq_equiv]; change byte.val = 127 ∨ byte.val = 255; omega
    rcases pair with rfl | rfl
  all_goals
    apply from_label
    simp only [head_vif_info, proof_nonprimary_vif, ProductionVifMetadataPath.coding_exact]
    simp +decide [ProductionVifMetadataPath.codingOf, labeled, lift, bind_ok]
  all_goals rfl


#print axioms head_eq_expected

end ProductionSpecialVif
