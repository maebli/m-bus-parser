import WirelessShortApplicationProof
import WirelessRootRecordSelectionConfiguration

open Aeneas Aeneas.Std Result m_bus_parser m_bus_application_layer

namespace ProductionTransportPayload

def wireEncrypted (low high : U8) : Bool :=
  decide (high.val % 32 ≠ 0 ∧ (high.val % 32 ≠ 5 ∨ low.val / 16 ≠ 0))

theorem wire_encryption (header : m_bus_core.ConfigurationField) (low high : U8)
    (raw : header.raw.val = low.val + 256 * high.val) :
    RootRecordSelection.encrypted header = wireEncrypted low high := by
  have lt : low.val < 256 := by scalar_tac
  have upper : (low.val + 256 * high.val) / 256 = high.val := by omega
  have lower : (low.val + 256 * high.val) % 256 = low.val := by omega
  simp [RootRecordSelection.encrypted, wireEncrypted, raw, upper, lower]

theorem short_complete (ci access status low high : U8) (payload : List U8)
    {app : ProductionShortApplication.App}
    (agrees : ProductionShortApplication.agrees ci (access :: status :: low :: high :: payload) app) :
    ∃ header bytes, app = .Ok (.VariableDataStructureWithShortTplHeader none none header bytes) ∧
      header.configuration_field.raw.val = low.val + 256 * high.val ∧ bytes.val = payload := by
  cases app with
  | Err => simp [ProductionShortApplication.agrees] at agrees
  | Ok block =>
    cases block <;> simp [ProductionShortApplication.agrees] at agrees
    rename_i first second header bytes
    cases first <;> cases second <;> simp at agrees
    exact ⟨header, bytes, rfl, agrees.2.2.2.1, agrees.2.2.2.2⟩

end ProductionTransportPayload
