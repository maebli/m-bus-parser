import ProductionWiredFieldExtent
import FixedOnWiredInteger
import BcdFastOnWired
import CalendarProofOnWiredExtent

open Aeneas Aeneas.Std Result WP m_bus_parser
open m_bus_application_layer.data_information ProductionWiredFieldExtent
open ProductionCalendar FieldDecode

namespace ProductionWiredFixedFieldExtent

theorem binary (kind : DataFieldCoding) (width : Usize)
    (fixed : ProductionIntegerPublic.fixedWidth kind = some width) : CodingExtent kind := by
  intro input order
  apply spec_mono (ProductionIntegerPublic.fixed_ordered kind input width order fixed)
  intro result verified
  cases result with
  | Err _ => trivial
  | Ok field =>
    unfold ProductionIntegerPublic.agrees at verified
    split at verified
    · simpa [FieldExtent, verified.1] using (show width.val + 0 ≤ input.val.length by assumption)
    · contradiction

theorem decimal (kind : DataFieldCoding) (digits : Usize)
    (fixed : ProductionBcd.fixedDigits kind = some digits) : CodingExtent kind := by
  intro input order
  apply spec_mono (ProductionBcd.fixed_ordered kind digits input order fixed)
  intro result verified
  cases result with
  | Err _ => trivial
  | Ok field =>
    unfold ProductionBcd.fastAgrees at verified
    split at verified
    · obtain ⟨_, _, _, _, _, size, _⟩ := verified
      simpa [FieldExtent, size] using (show digits.val / 2 ≤ input.val.length by assumption)
    · contradiction

theorem date_g : CodingExtent .DateTypeG := by
  intro input order
  rw [dateG, spec_ok]
  rcases wire : input.val with _ | ⟨day, _ | ⟨month, tail⟩⟩ <;> simp [wire, typeGOutcome, FieldExtent]

theorem time_j : CodingExtent .DateTimeTypeJ := by
  intro input order
  rw [timeJ, spec_ok]
  rcases wire : input.val with _ | ⟨s, _ | ⟨m, _ | ⟨h, tail⟩⟩⟩ <;> simp [wire, typeJOutcome, FieldExtent]

theorem date_time_f : CodingExtent .DateTimeTypeF := by
  intro input order
  rw [dateTimeF, spec_ok]
  rcases wire : input.val with _ | ⟨mi, _ | ⟨h, _ | ⟨day, _ | ⟨month, tail⟩⟩⟩⟩ <;>
    simp [wire, typeFOutcome, FieldExtent]

theorem date_time_i : CodingExtent .DateTimeTypeI := by
  intro input order
  rw [dateTimeI, spec_ok]
  rcases wire : input.val with _ | ⟨s, _ | ⟨mi, _ | ⟨h, _ | ⟨day, _ | ⟨month, _ | ⟨extra, tail⟩⟩⟩⟩⟩⟩ <;>
    simp [wire, typeIOutcome, FieldExtent]

def Remaining : DataFieldCoding → Prop
  | .Real32Bit | .VariableLength => True
  | _ => False

theorem covered (remaining : ∀ kind, Remaining kind → CodingExtent kind) (kind : DataFieldCoding) :
    CodingExtent kind := by
  cases kind
  all_goals first
    | exact binary _ _ rfl
    | exact decimal _ _ rfl
    | exact date_g
    | exact time_j
    | exact date_time_f
    | exact date_time_i
    | exact remaining _ True.intro
    | solve | intro input order; simp [DataFieldCoding.parse_with_order, FieldExtent, spec_ok]
    | rename_i special; cases special <;> intro input order <;>
        simp [DataFieldCoding.parse_with_order, FieldExtent, spec_ok, Slice.len]

#print axioms covered

end ProductionWiredFixedFieldExtent
