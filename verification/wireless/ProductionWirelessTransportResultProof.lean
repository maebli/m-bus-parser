import ProductionWirelessWireApplicationProof
import WirelessShortIteratorProof
import WirelessLongApplicationProof

open Aeneas Aeneas.Std Result WP m_bus_parser mbus_data
open m_bus_parser.wireless_mbus_link_layer m_bus_parser.m_bus_application_layer
open ProductionWirelessDispatch ProductionWirelessWireApplication

namespace ProductionWirelessTransportResult

def packetResult (frame : WirelessFrame) (strict : Bool) (application : AppResult) :
    core.result.Result Packet MbusError :=
  if strict then require (packetOf frame application) else .Ok (packetOf frame application)

private theorem assemble_transport (frame : WirelessFrame) (strict : Bool) (application : AppResult)
    (ordinary : ellOnly frame.control_field frame.data.val = none)
    (parsed : UserDataBlock.parse frame.data strict = ok application) :
    outcomeWith ProductionRootApplication.assembly (ok (.Ok frame)) strict =
      ok (packetResult frame strict application) := by
  have routed := (ProductionPublicDispatch.exact frame.data strict).symm.trans parsed
  cases strict <;> simp [outcomeWith, ProductionRootApplication.assembly, ordinary, routed, packetResult]

private theorem returned {specification : AppResult → Prop} (input : Result AppResult)
    (checked : input ⦃ specification ⦄) :
    ∃ result, input = ok result ∧ specification result := by
  generalize actual : input = value at checked ⊢
  cases value with
  | div => exact False.elim (spec_div.mp checked)
  | vis effect next => exact False.elim ((spec_vis effect next).mp checked)
  | ret result => exact ⟨result, rfl, (spec_ok _).mp checked⟩

theorem short_after_link (frame : WirelessFrame) (strict : Bool) (ci : U8) (tail : List U8)
    (supported : ProductionShortApplication.ShortCI ci) (wire : frame.data.val = ci :: tail) :
    ∃ application, ProductionShortApplication.agrees ci
      (frame.data.val.drop (ProductionShortApplication.headerStart ci).val) application ∧
      outcomeWith ProductionRootApplication.assembly (ok (.Ok frame)) strict =
        ok (packetResult frame strict application) := by
  have ordinary : ellOnly frame.control_field frame.data.val = none := by
    rw [wire]
    rcases supported with rfl | rfl | range
    · rfl
    · rfl
    · have bounds := range.1
      have i : ci ≠ 0x8C#u8 := by intro h; rw [h] at bounds; scalar_tac
      have iii : ci ≠ 0x8E#u8 := by intro h; rw [h] at bounds; scalar_tac
      unfold ellOnly
      split <;> simp_all
      split <;> simp_all
      all_goals exact False.elim (by first | exact i rfl | exact iii rfl)
  obtain ⟨decoded, run, exact⟩ :=
    returned _ (ProductionShortIterator.public_correct frame.data strict ci tail supported wire)
  exact ⟨decoded, exact, assemble_transport frame strict decoded ordinary run⟩

theorem long_after_link (frame : WirelessFrame) (strict : Bool) (ci : U8) (tail : List U8)
    (control : ControlInformation) (order : Bool)
    (supported : ProductionLongApplication.Route ci control order) (wire : frame.data.val = ci :: tail) :
    ∃ application, ProductionLongApplication.agrees ci order tail application ∧
      outcomeWith ProductionRootApplication.assembly (ok (.Ok frame)) strict =
        ok (packetResult frame strict application) := by
  have ordinary : ellOnly frame.control_field frame.data.val = none := by
    rw [wire]
    cases supported <;> rfl
  obtain ⟨decoded, run, exact⟩ :=
    returned _ (ProductionLongApplication.public_correct frame.data strict ci control order supported tail wire)
  exact ⟨decoded, exact, assemble_transport frame strict decoded ordinary run⟩

theorem short_records (frame : WirelessFrame) (header : ShortTplHeader) (bytes : Slice U8) :
    (packetOf frame (.Ok (.VariableDataStructureWithShortTplHeader none none header bytes))).data_records =
      if RootRecordSelection.encrypted header.configuration_field then none
      else some ⟨0#usize, bytes, false⟩ := rfl

theorem long_records (frame : WirelessFrame) (header : LongTplHeader) (bytes : Slice U8) :
    (packetOf frame (.Ok (.VariableDataStructureWithLongTplHeader none none header bytes))).data_records =
      if RootRecordSelection.encrypted header.short_tpl_header.configuration_field then none
      else some ⟨0#usize, bytes, header.lsb_order⟩ := rfl

theorem compatible_error (frame : WirelessFrame) (error : m_bus_core.ApplicationLayerError) :
    packetResult frame false (.Err error) = .Ok ⟨frame, none, none, some error⟩ := rfl

theorem strict_error (frame : WirelessFrame) (error : m_bus_core.ApplicationLayerError) :
    packetResult frame true (.Err error) = .Err (.ApplicationLayerError error) := rfl

def HandlesTransport (read : Bool → Result (core.result.Result Packet MbusError))
    (frame : WirelessFrame) : Prop :=
  ∀ (strict : Bool) (ci : U8) (tail : List U8), frame.data.val = ci :: tail →
    (ProductionShortApplication.ShortCI ci →
      ∃ application,
        ProductionShortApplication.agrees ci
          (frame.data.val.drop (ProductionShortApplication.headerStart ci).val) application ∧
        read strict = ok (packetResult frame strict application)) ∧
    (∀ control order, ProductionLongApplication.Route ci control order →
      ∃ application, ProductionLongApplication.agrees ci order tail application ∧
        read strict = ok (packetResult frame strict application))

private theorem handles_transport
    (read : Bool → Result (core.result.Result Packet MbusError)) (frame : WirelessFrame)
    (assembled : ∀ strict, read strict =
      outcomeWith ProductionRootApplication.assembly (ok (.Ok frame)) strict) :
    HandlesTransport read frame := by
  intro strict ci tail wire
  constructor
  · intro header
    obtain ⟨app, actual, same⟩ := short_after_link frame strict ci tail header wire
    exact ⟨app, actual, (assembled strict).trans same⟩
  · intro control order header
    obtain ⟨app, actual, same⟩ := long_after_link frame strict ci tail control order header wire
    exact ⟨app, actual, (assembled strict).trans same⟩

theorem public_raw (data : Slice U8) :
    ∃ decoded, ProductionWireless.frameOutcome data true decoded ∧
      ∀ frame, decoded = .Ok frame →
        HandlesTransport
          (fun strict => if strict then ProductionWirelessDispatch.strict data else legacy data)
          frame := by
  obtain ⟨decoded, agrees, compatible, strict⟩ := ProductionWirelessWireApplication.public_raw data
  refine ⟨decoded, agrees, ?_⟩
  intro frame accepted
  subst decoded
  apply handles_transport
  intro mode
  cases mode
  · exact compatible
  · exact strict

open scoped Classical in
theorem normalized_from_wire (data buffer : Slice U8) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      (if ProductionWirelessValidator.strips data buffer then
        wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
        written.val = wire.val ++ buffer.val.drop wire.val.length
       else wire = data ∧ written = buffer) ∧
      ProductionWireless.frameOutcome wire (if ProductionWirelessValidator.strips data buffer then false else true)
        decoded ∧
      ∀ frame, decoded = .Ok frame → HandlesTransport (normalizedApplication data buffer) frame := by
  obtain ⟨wire, written, decoded, bytes, link, _, assembled⟩ :=
    ProductionWirelessWireApplication.normalized_from_wire data buffer
  refine ⟨wire, written, decoded, bytes, link, ?_⟩
  intro frame accepted
  subst decoded
  exact handles_transport _ frame assembled

theorem accepted_format_a_from_wire (data buffer : Slice U8) (format : FormatAFrame)
    (integrity : FormatAFrame.new_strict data = ok (some format))
    (capacity : data.val.length ≤ buffer.val.length) :
    ∃ (wire written : Slice U8) (decoded : core.result.Result WirelessFrame FrameError),
      wire.val = ProductionWirelessStrip.normalizedFrame ProductionWirelessChunk.payload data.val ∧
      written.val = wire.val ++ buffer.val.drop wire.val.length ∧
      ProductionWireless.frameOutcome wire false decoded ∧
      ∀ frame, decoded = .Ok frame →
        HandlesTransport (fun strict => if strict then normalizedApplication data buffer true
          else crcFree wire) frame := by
  obtain ⟨wire, written, decoded, bytes, suffix, link, compatible, strict⟩ :=
    ProductionWirelessWireApplication.accepted_format_a_from_wire data buffer format integrity capacity
  refine ⟨wire, written, decoded, bytes, suffix, link, ?_⟩
  intro frame accepted
  subst decoded
  apply handles_transport
  intro mode
  cases mode
  · exact compatible
  · exact strict true

#print axioms short_after_link
#print axioms long_after_link
#print axioms short_records
#print axioms long_records
#print axioms public_raw
#print axioms normalized_from_wire
#print axioms accepted_format_a_from_wire

end ProductionWirelessTransportResult
