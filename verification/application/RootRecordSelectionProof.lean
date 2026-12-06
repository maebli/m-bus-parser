import RootEllEncryption
import RootConfigurationProtection

open Aeneas Aeneas.Std Result WP m_bus_parser m_bus_parser.m_bus_application_layer
open m_bus_parser.m_bus_application_layer.extended_link_layer
open m_bus_parser.m_bus_core m_bus_parser.mbus_data

namespace RootRecordSelection

def linkEncrypted : Option ExtendedLinkLayer → Bool
  | some ell => ellEncrypted ell
  | none => false

def selectedRecords : UserDataBlock → Option DataRecords
  | .VariableDataStructureWithLongTplHeader _ _ header bytes =>
    if encrypted header.short_tpl_header.configuration_field then none else some ⟨0#usize, bytes, header.lsb_order⟩
  | .VariableDataStructureWithShortTplHeader link _ header bytes =>
    if linkEncrypted link || encrypted header.configuration_field then none else some ⟨0#usize, bytes, false⟩
  | .VariableDataStructureWithoutTplHeader _ bytes => some ⟨0#usize, bytes, false⟩
  | _ => none

theorem records_exact (block : UserDataBlock) :
    records_from_owned_block block = ok (block, selectedRecords block) := by
  cases block <;> simp [records_from_owned_block, selectedRecords, configuration_exact,
    DataRecords.with_wire_order, parse_data_records, DataRecords.new]
  case VariableDataStructureWithLongTplHeader => split <;> rfl
  case VariableDataStructureWithShortTplHeader link auth header bytes =>
    cases link <;> simp [linkEncrypted, ell_exact] <;> repeat' (split <;> simp_all)

#print axioms ell_exact
#print axioms records_exact

end RootRecordSelection
