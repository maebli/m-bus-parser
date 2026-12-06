import WiredMessageTransportProof
import WiredCompactHeaderProof
import WiredSitpProof

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer application_message m_bus_core

namespace ProductionWiredMessageTotal

def Returns {α : Type} (run : Result α) : Prop := ∃ value, run = ok value

def ResidualPayloadReturns : Prop :=
  ∀ (protocol : ApplicationProtocol) (data : Slice U8),
    (protocol = .ClockSet ∨ protocol = .ClockAdjust ∨
      protocol = .Format) →
    Returns (ApplicationMessage.proof_message_payload protocol data)

private theorem from_spec {α : Type} {run : Result α} {property : α → Prop}
    (checked : run ⦃ property ⦄) : Returns run := by
  cases evaluated : run <;> simp_all [Returns]

private theorem compact_returns (data : Slice U8) :
    Returns (ApplicationMessage.proof_message_payload .Compact data) := by
  obtain ⟨decoded, checked⟩ := from_spec (ProductionCompactHeaderProof.parse_correct data)
  cases decoded <;> simp [Returns, ApplicationMessage.proof_message_payload,
    ApplicationMessage.proof_compact_payload, checked]

private theorem payload_returns (residual : ResidualPayloadReturns)
    (protocol : ApplicationProtocol) (data : Slice U8) :
    Returns (ApplicationMessage.proof_message_payload protocol data) := by
  by_cases supported : ProductionMessage.Common protocol
  · exact ⟨_, ProductionMessage.common_payload ProductionPublicDispatch.first_byte protocol data supported⟩
  cases protocol <;> simp [ProductionMessage.Common] at supported
  case ClockSet => exact residual .ClockSet data (by simp)
  case ClockAdjust => exact residual .ClockAdjust data (by simp)
  case SecurityTransfer =>
    simpa [ApplicationMessage.proof_message_payload] using from_spec (ProductionSitp.parse_correct data)
  case Format => exact residual .Format data (by simp)
  all_goals try exact compact_returns data
  all_goals simp [Returns, ApplicationMessage.proof_message_payload]

private theorem accepted_returns (residual : ResidualPayloadReturns) (message : ApplicationMessage) :
    Returns (message.proof_accept_message) := by
  rw [ApplicationMessage.proof_accept_message, ProductionMessageTransport.protection_exact]
  cases flag : ProductionMessageTransport.protection message.transport_header
  · obtain ⟨decoded, evaluated⟩ := payload_returns residual message.protocol message.payload
    cases decoded <;> simp [Returns, Std.bind_ok, evaluated]
  · simp [Returns, Std.bind_ok]

private theorem long_returns (data : Slice U8) (ci : U8) :
    Returns (ProductionMessageTransport.long data.val ci) := by
  unfold ProductionMessageTransport.long
  rcases data.val with _ | ⟨i0, _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, _ |
    ⟨low, _ | ⟨high, _ | ⟨version, _ | ⟨device, rest⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp [Returns]
  obtain ⟨identifier, idRun⟩ := from_spec (ProductionMessageTransport.identification_exact
    (Array.make 4#usize [i0, i1, i2, i3]))
  obtain ⟨dev, returned⟩ := ProductionMessageTransport.device_returns device
  cases identifier <;> cases ProductionMessageTransport.short rest ci <;> simp_all

private theorem header_returns (width : Usize) (body : Slice U8) (ci : U8) :
    Returns (ApplicationMessage.proof_message_header width body ci) := by
  rw [ProductionMessageTransport.header_exact]
  unfold ProductionMessageTransport.header
  split
  · cases ProductionMessageTransport.short body.val ci <;> simp [Returns]
  · obtain ⟨value, returned⟩ := long_returns body ci
    cases value <;> simp [Returns, returned]
  · simp [Returns]

def messageControl : ControlInformation → Bool
  | .ResetAtApplicationLevel | .SendData | .ApplicationLayerNoTransport | .SelectSlave |
    .ResponseWithVariableDataStructure _ | .DataSentWithLongTransportLayer | .ResponseWithFixedDataStructure |
    .ApplicationLayerShortTransport | .DataSentWithShortTransportLayer |
    .ExtendedLinkLayerI | .ExtendedLinkLayerIII | .ExtendedLinkLayerII => false
  | _ => true

set_option linter.unusedSimpArgs false in
private theorem route_returns (control : ControlInformation) (data : Slice U8)
    (selected : messageControl control = true) :
    ∃ result, ApplicationMessage.proof_message_route control data = ok result ∧
      ∀ p width, result = .Ok (p, width) → width.val ≤ 255 := by
  cases control <;> simp_all [messageControl, ApplicationMessage.proof_message_route, lift,
    core.convert.num.FromUsizeU8.from_val_eq]
  scalar_tac

attribute [local simp] core.option.Option.ok_or core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame.from

theorem worker_returns (residual : ResidualPayloadReturns)
    (data : Slice U8) (control : ControlInformation) (routed : messageControl control = true) :
    Returns (UserDataBlock.proof_dispatch_message data control) := by
  obtain ⟨selected, selection, bounded⟩ := route_returns control data routed
  unfold UserDataBlock.proof_dispatch_message ApplicationMessage.parse
  rw [selection]
  cases selected with
  | Err error => simp [Returns]
  | Ok route =>
    obtain ⟨protocol, width⟩ := route
    have fit := bounded protocol width rfl
    have addition := Usize.add_spec (x := 1#usize) (y := width) (by scalar_tac)
    obtain ⟨start, additionRan⟩ := from_spec addition
    simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    rcases bytes : data.val with _ | ⟨ci, tail⟩
    · simp [Returns, core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, bytes]
    have next := ProductionMessage.drop_one data (by simp [bytes])
    obtain ⟨transport, headerRan⟩ := header_returns width (data.drop 1#usize) ci
    have first : core.slice.Slice.first data = ok (some ci) := by
      change ok data.val.head? = _
      rw [bytes]
      rfl
    simp [core.slice.Slice.get, next, first, headerRan]
    cases transport with
    | Err error => simp [Returns]
    | Ok header =>
      rw [additionRan, Std.bind_ok]
      by_cases within : start.val ≤ data.val.length
      · obtain ⟨message, evaluated⟩ := accepted_returns residual
          ⟨ci, protocol, header, none, none, data.drop start⟩
        cases message <;> simp [Returns, core.slice.index.SliceIndexRangeFromUsizeSlice.get, within, evaluated]
      · simp [Returns, core.slice.index.SliceIndexRangeFromUsizeSlice.get, within]

#print axioms worker_returns

end ProductionWiredMessageTotal
