import ProductionWirelessRootProof
import RootProductionWirelessDispatchProof
import WirelessProductionApplicationEntryProof
import RootExtendedLinkProof

open Aeneas Aeneas.Std Result WP m_bus_parser mbus_data
open m_bus_parser.m_bus_application_layer m_bus_parser.m_bus_application_layer.extended_link_layer
open m_bus_parser.wireless_mbus_link_layer

namespace ProductionRootApplication

open ProductionWirelessDispatch

noncomputable def assembly (frame : WirelessFrame) (strict : Bool) : Result Packet := do
  match ellOnly frame.control_field frame.data.val with
  | some format =>
    match ExtendedLinkProof.expected format (frame.data.val.drop 1) with
    | .Ok (ell, _) => ok (packetOf frame (.Ok (.ExtendedLinkLayerOnly ell)))
    | .Err error => ok (packetOf frame (.Err error))
  | none =>
    let result ← ProductionApplicationEntry.outcome frame.data strict
    ok (packetOf frame result)

theorem assembly_exact (frame : WirelessFrame) (strict : Bool)
    (first : ProductionApplicationEntry.FirstLaw frame.data)
    (marker : ProductionApplicationEntry.AuthMarkerLaw frame.data) :
    MbusDataAWirelessFrame.from_wireless_frame_with frame strict = assembly frame strict := by
  rw [dispatch_exact]
  unfold ProductionWirelessDispatch.assembly assemblyWith assembly
  cases ellOnly frame.control_field frame.data.val with
  | none =>
    cases strict
    · simp [ProductionApplicationEntry.compatible_exact frame.data first marker]
    · simp [ProductionApplicationEntry.strict_afl_exact frame.data first marker]
  | some format =>
    simp [ExtendedLinkProof.parse_exact]
    rfl

abbrev FirstLaw := ∀ data, ProductionApplicationEntry.FirstLaw data
abbrev AuthMarkerLaw := ∀ data, ProductionApplicationEntry.AuthMarkerLaw data

private theorem assembly_eq (first : FirstLaw) (marker : AuthMarkerLaw) :
    ProductionWirelessDispatch.assembly = assembly := by
  funext frame strict
  exact (dispatch_exact frame strict).symm.trans (assembly_exact frame strict (first _) (marker _))

theorem legacy_exact (data : Slice U8) (first : FirstLaw) (marker : AuthMarkerLaw) :
    legacy data = outcomeWith assembly (link data) false := by
  rw [ProductionWirelessDispatch.legacy_exact]
  exact congrArg (fun assemble => outcomeWith assemble (link data) false) (assembly_eq first marker)

theorem crc_free_exact (data : Slice U8) (first : FirstLaw) (marker : AuthMarkerLaw) :
    crcFree data = outcomeWith assembly (WirelessFrame.from_crc_free data) false := by
  rw [ProductionWirelessDispatch.crc_free_exact]
  exact congrArg (fun assemble => outcomeWith assemble (WirelessFrame.from_crc_free data) false)
    (assembly_eq first marker)

theorem strict_exact (data : Slice U8) (first : FirstLaw) (marker : AuthMarkerLaw) :
    strict data = outcomeWith assembly (link data) true := by
  rw [ProductionWirelessDispatch.strict_exact]
  exact congrArg (fun assemble => outcomeWith assemble (link data) true) (assembly_eq first marker)

theorem from_wire (data : Slice U8) (detectCrc : Bool)
    (first : FirstLaw) (marker : AuthMarkerLaw)
    (convert : ProductionWireless.OptionLaw)
    (crcSupport : detectCrc = true → ProductionWireless.ThenSomeLaw ∧
      m_bus_parser.core.intrinsics.assume true = ok ()) :
    ∃ decoded, ProductionWireless.frameOutcome data detectCrc decoded ∧
      ProductionWirelessRoot.parse detectCrc data = outcomeWith assembly (ok decoded) false := by
  have admitted := ProductionWirelessRoot.linked data detectCrc (first data) convert crcSupport
  cases output : ProductionWirelessRoot.link detectCrc data with
  | vis _ _ => simp [output] at admitted
  | div => simp [output] at admitted
  | ret decoded =>
    refine ⟨decoded, ?_, ?_⟩
    · simpa [output, spec_ok] using admitted
    · cases detectCrc
      · change crcFree data = _
        rw [crc_free_exact data first marker]
        exact congrArg (fun result => outcomeWith assembly result false) output
      · change legacy data = _
        rw [legacy_exact data first marker]
        exact congrArg (fun result => outcomeWith assembly result false) output

theorem strict_from_wire (data : Slice U8) (first : FirstLaw) (marker : AuthMarkerLaw)
    (convert : ProductionWireless.OptionLaw) (law : ProductionWireless.ThenSomeLaw)
    (assumeTrue : m_bus_parser.core.intrinsics.assume true = ok ()) :
    ∃ decoded, ProductionWireless.frameOutcome data true decoded ∧
      strict data = outcomeWith assembly (ok decoded) true := by
  have admitted := ProductionWirelessRoot.linked data true (first data) convert (fun _ => ⟨law, assumeTrue⟩)
  cases output : ProductionWirelessRoot.link true data with
  | vis _ _ => simp [output] at admitted
  | div => simp [output] at admitted
  | ret decoded =>
    refine ⟨decoded, ?_, ?_⟩
    · simpa [output, spec_ok] using admitted
    · rw [strict_exact data first marker]
      exact congrArg (fun result => outcomeWith assembly result true) output

#print axioms from_wire
#print axioms strict_from_wire

end ProductionRootApplication
