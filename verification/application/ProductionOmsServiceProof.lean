import OmsCiService
import ProductionMessageControl

open m_bus_parser Aeneas Aeneas.Std Result m_bus_application_layer application_message
open OmsCiTable ProductionWireControl ProductionWirelessMessageExact

namespace ProductionOmsService

def messageService : ApplicationProtocol → Option Service
  | .ApplicationResetOrSelect => some .resetOrSelect
  | .RequestSelectedApplication => some .requestSelection
  | .SelectedApplication => some .selectedApplication
  | .TlsHandshake => some .tls
  | .DlmsCosem => some .dlms
  | .Sml => some .sml
  | .ClockSet | .ClockAdjust => some .clockSync
  | .ApplicationError => some .applicationError
  | .Alarm => some .alarm
  | .TransportOnly => some .transportOnly
  | .NetworkManagement => some .networkManagement
  | .ImageTransfer => some .imageTransfer
  | .SecurityTransfer => some .securityTransfer
  | .SetBaudRate rate => some (.setBaud rate.val)
  | .LegacyHashProcedure procedure => some (.legacyHash procedure.val)
  | _ => none

def route (byte : U8) (length : Nat) : Option ServiceHeader :=
  if byte = 0x90#u8 then some (.authentication, .authentication)
  else match bodyChoice byte.val length with
  | some .ResetAtApplicationLevel => some (.resetOrSelect, .transport 0)
  | some .SelectSlave => some (.deviceSelection, .transport 0)
  | some .SendData => some (.meterCommand, .transport 0)
  | some .DataSentWithShortTransportLayer => some (.meterCommand, .transport 4)
  | some .DataSentWithLongTransportLayer => some (.meterCommand, .transport 12)
  | some (.ResponseWithVariableDataStructure _) => some (.meterResponse, .transport 12)
  | some .ApplicationLayerShortTransport => some (.wirelessResponse, .transport 4)
  | some .ExtendedLinkLayerI => some (.extendedLink, .extendedLink 2)
  | some .ExtendedLinkLayerIII => some (.extendedLink, .extendedLink 10)
  | _ => (ProductionMessageControl.wireRoute byte length).bind fun (protocol, width) =>
      (messageService protocol).map fun value => (value, .transport width.val)

def expected (byte length : Nat) : Option ServiceHeader :=
  if byte = 0xCF then none
  else if !generationFive ∨ length < 5 then
    match byte with
    | 0x92 => some (.legacyHash 2, .transport 0)
    | 0x93 => some (.legacyHash 3, .transport 0)
    | _ => service byte
  else service byte

private theorem length_class (byte : U8) (length : Nat) :
    route byte length = route byte (if length < 5 then 0 else 5) ∧
      expected byte.val length = expected byte.val (if length < 5 then 0 else 5) := by
  by_cases small : length < 5 <;> simp [route, ProductionMessageControl.wireRoute,
    bodyChoice, expected, small]

set_option maxHeartbeats 10000000 in
theorem table1_exact (byte : U8) (length : Nat)
    (assigned : table1.contains byte.val = true) : route byte length = expected byte.val length := by
  obtain ⟨left, right⟩ := length_class byte length
  rw [left, right]
  by_cases short : length < 5
  all_goals
    simp only [short, ↓reduceIte]
    obtain ⟨⟨n⟩⟩ := byte
    change Fin 256 at n
    fin_cases n <;> first | contradiction | rfl

theorem within_profile (profile : Profile) (byte : U8) (length : Nat)
    (applicable : OmsCiTable.applicable profile byte.val = true) :
    route byte length = service byte.val := by
  have assigned := (Bool.and_eq_true_iff.mp applicable).1
  have outside : byte.val ≠ 0x92 ∧ byte.val ≠ 0x93 ∧ byte.val ≠ 0xCF := by
    refine ⟨?_, ?_, ?_⟩
    all_goals
      intro equal
      rw [equal] at applicable
      cases profile <;> contradiction
  rw [table1_exact byte length assigned]
  unfold expected
  rw [ite_eq_right outside.2.2]
  split
  · split <;> simp_all
  · rfl

theorem adaptation_rejected (body : Slice U8) :
    ProductionApplicationEntry.controlOutcome body 0xCF#u8 =
      ok (.Err (.InvalidControlInformation 0xCF#u8)) := by
  rw [control_at_body]
  simp [bodyChoice, selected, outcome]

theorem legacy_without_short_header (length : Nat) (legacy : generationFive = false ∨ length < 5) :
    route 0x92#u8 length = some (.legacyHash 2, .transport 0) ∧
    route 0x93#u8 length = some (.legacyHash 3, .transport 0) := by
  rw [table1_exact _ _ (by decide), table1_exact _ _ (by decide)]
  rcases legacy with feature | short <;> simp [expected, *]

private theorem classified_message (byte : U8) (length : Nat) (protocol : ApplicationProtocol) (width : U8)
    (row : ProductionMessageControl.wireRoute byte length = some (protocol, width)) :
    route byte length = (messageService protocol).map (fun value => (value, .transport width.val)) := by
  have ordinary : byte ≠ 0x90#u8 := by intro same; simp [ProductionMessageControl.wireRoute, same] at row
  have mapped := row
  simp only [ProductionMessageControl.wireRoute, ordinary, ↓reduceIte] at mapped
  cases chosen : bodyChoice byte.val length with
  | none => simp [chosen] at mapped
  | some information =>
    have observed : route byte length = (some (protocol, width)).bind (fun (p, w) =>
        (messageService p).map fun value => (value, .transport w.val)) := by
      cases information <;> simp [route, ordinary, chosen, row] <;>
        simp [chosen, protocolRoute] at mapped
    exact observed

theorem message_in_profile (body : Slice U8) (strict : Bool) (profile : Profile)
    (byte : U8) (tail : List U8) (protocol : ApplicationProtocol) (width : U8)
    (bytes : body.val = byte :: tail)
    (applies : OmsCiTable.applicable profile byte.val = true)
    (row : ProductionMessageControl.wireRoute byte (tail.length + 1) = some (protocol, width)) :
    (messageService protocol).map (fun value => (value, .transport width.val)) = service byte.val ∧
      (if strict then parse_application_layer_strict_afl body else parse_application_layer body) =
        message body byte protocol width := by
  exact ⟨(classified_message byte _ protocol width row).symm.trans (within_profile profile byte _ applies),
    ProductionMessageControl.parsed body strict byte tail protocol width bytes row⟩

def delegated : ApplicationProtocol → Prop
  | .DlmsCosem | .Sml | .TlsHandshake | .NetworkManagement | .ImageTransfer |
    .ApplicationResetOrSelect | .SelectedApplication => True
  | _ => False

theorem delegated_payload (protocol : ApplicationProtocol) (payload : Slice U8)
    (external : delegated protocol) :
    ApplicationMessage.proof_message_payload protocol payload = ok (.Ok (.External payload)) := by
  cases protocol <;> first | contradiction | rfl

theorem gen5_short_transport (length : Nat) (gen5 : generationFive = true)
    (completeHeader : 5 ≤ length) :
    route 0x92#u8 length = some (.networkManagement, .transport 4) ∧
    route 0x93#u8 length = some (.transportOnly, .transport 4) := by
  rw [table1_exact _ _ (by decide), table1_exact _ _ (by decide)]
  simp [expected, service, gen5, Nat.not_lt_of_ge completeHeader]

#print axioms table1_exact
#print axioms within_profile
#print axioms adaptation_rejected
#print axioms legacy_without_short_header
#print axioms message_in_profile
#print axioms delegated_payload
#print axioms gen5_short_transport

end ProductionOmsService
