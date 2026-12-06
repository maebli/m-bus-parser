import WirelessRootEllIi
import RootProductionWirelessDispatchProof

open Aeneas Aeneas.Std Result m_bus_parser
open m_bus_parser.mbus_data m_bus_parser.wireless_mbus_link_layer

namespace ProductionApplicationEllII

open ProductionWirelessDispatch

noncomputable def application (data : Slice U8) (strict : Bool) : Result AppResult :=
  match ExtendedLinkProof.expected .FormatII (data.val.drop 1) with
  | .Err error => ok (.Err error)
  | .Ok (ell, _) =>
    ProductionEllIiInner.afterSecurity ell 0x8D#u8 (data.drop 9#usize)
      strict (RootRecordSelection.ellEncrypted ell)

theorem application_exact (data : Slice U8) (strict : Bool)
    (head : data.val.head? = some 0x8D#u8) :
    m_bus_application_layer.UserDataBlock.parse data strict = application data strict := by
  rw [ProductionEllIiInner.dispatches data strict head]
  unfold ProductionEllIiInner.outcome application
  cases ExtendedLinkProof.expected .FormatII (data.val.drop 1) with
  | Err error => rfl
  | Ok fields =>
    obtain ⟨ell, consumed⟩ := fields
    simp only [RootRecordSelection.ell_exact, bind_ok]

noncomputable def packet (frame : WirelessFrame) (strict : Bool) : Result Packet := do
  let decoded ← application frame.data strict
  ok (packetOf frame decoded)

theorem wireless_assembly (frame : WirelessFrame) (strict : Bool)
    (head : frame.data.val.head? = some 0x8D#u8) :
    MbusDataAWirelessFrame.from_wireless_frame_with frame strict = packet frame strict := by
  have ordinary : ellOnly frame.control_field frame.data.val = none := by
    rcases wire : frame.data.val with _ | ⟨byte, rest⟩
    · simp [ellOnly]
    · simp [wire] at head
      subst byte
      rfl
  rw [dispatch_exact]
  unfold assembly assemblyWith packet
  rw [ordinary]
  cases strict
  · change (do
      let result ← m_bus_application_layer.UserDataBlock.parse frame.data false
      ok (packetOf frame result)) = _
    rw [application_exact frame.data false head]
    rfl
  · change (do
      let result ← m_bus_application_layer.UserDataBlock.parse frame.data true
      ok (packetOf frame result)) = _
    rw [application_exact frame.data true head]
    rfl

theorem legacy_from_link (data : Slice U8) (frame : WirelessFrame)
    (decoded : link data = ok (.Ok frame)) (head : frame.data.val.head? = some 0x8D#u8) :
    legacy data = (do let value ← packet frame false; ok (.Ok value)) := by
  rw [legacy_exact, decoded]
  simp only [outcomeWith, bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [← dispatch_exact, wireless_assembly frame false head]

theorem crc_free_from_link (data : Slice U8) (frame : WirelessFrame)
    (decoded : WirelessFrame.from_crc_free data = ok (.Ok frame))
    (head : frame.data.val.head? = some 0x8D#u8) :
    crcFree data = (do let value ← packet frame false; ok (.Ok value)) := by
  rw [crc_free_exact, decoded]
  simp only [outcomeWith, bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [← dispatch_exact, wireless_assembly frame false head]

theorem strict_from_link (data : Slice U8) (frame : WirelessFrame)
    (decoded : link data = ok (.Ok frame)) (head : frame.data.val.head? = some 0x8D#u8) :
    ProductionWirelessDispatch.strict data = (do let value ← packet frame true; ok (require value)) := by
  rw [strict_exact, decoded]
  simp only [outcomeWith, bind_ok, ↓reduceIte]
  rw [← dispatch_exact, wireless_assembly frame true head]

#print axioms application_exact
#print axioms wireless_assembly
#print axioms legacy_from_link
#print axioms crc_free_from_link
#print axioms strict_from_link

end ProductionApplicationEllII
