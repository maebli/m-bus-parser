import WiredMessageTransportProof
import WiredAflNestedProof

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer application_message m_bus_core

namespace ProductionWiredMessageExact

abbrev Parsed (α : Type) := core.result.Result α ApplicationLayerError

def protocolRoute : ControlInformation → Option (ApplicationProtocol × U8)
  | .SynchronizeSlave => some (.Synchronize, 0#u8)
  | .RequestSelectedApplication => some (.RequestSelectedApplication, 0#u8)
  | .SetBaudRate300 => some (.SetBaudRate 300#u32, 0#u8)
  | .SetBaudRate600 => some (.SetBaudRate 600#u32, 0#u8)
  | .SetBaudRate1200 => some (.SetBaudRate 1200#u32, 0#u8)
  | .SetBaudRate2400 => some (.SetBaudRate 2400#u32, 0#u8)
  | .SetBaudRate4800 => some (.SetBaudRate 4800#u32, 0#u8)
  | .SetBaudRate9600 => some (.SetBaudRate 9600#u32, 0#u8)
  | .SetBaudRate19200 => some (.SetBaudRate 19200#u32, 0#u8)
  | .SetBaudRate38400 => some (.SetBaudRate 38400#u32, 0#u8)
  | .OutputRAMContent => some (.ReadRam, 0#u8)
  | .WriteRAMContent => some (.WriteRam, 0#u8)
  | .StartCalibrationTestMode => some (.StartCalibration, 0#u8)
  | .ReadEEPROM => some (.ReadEeprom, 0#u8)
  | .StartSoftwareTest => some (.StartSoftwareTest, 0#u8)
  | .HashProcedure procedure => some (.LegacyHashProcedure procedure, 0#u8)
  | .SendErrorStatus => some (.ApplicationError, 0#u8)
  | .ApplicationErrorShortTransport => some (.ApplicationError, 4#u8)
  | .ApplicationErrorLongTransport => some (.ApplicationError, 12#u8)
  | .SendAlarmStatus => some (.Alarm, 0#u8)
  | .AlarmShortTransport => some (.Alarm, 4#u8)
  | .AlarmLongTransport => some (.Alarm, 12#u8)
  | .SecurityTransferCommandLong => some (.SecurityTransfer, 12#u8)
  | .SecurityTransferResponseShort => some (.SecurityTransfer, 4#u8)
  | .ClockSyncAbsolute => some (.ClockSet, 12#u8)
  | .ClockSyncRelative => some (.ClockAdjust, 12#u8)
  | .ApplicationLayerFormatFrameNoTransport => some (.Format, 0#u8)
  | .ApplicationLayerFormatFrameShortTransport => some (.Format, 4#u8)
  | .ApplicationLayerFormatFrameLongTransport => some (.Format, 12#u8)
  | .ApplicationLayerCompactFrameNoTransport => some (.Compact, 0#u8)
  | .ApplicationLayerCompactFrameShortTransport => some (.Compact, 4#u8)
  | .CosemDataWithLongTransportLayer | .CosemApplicationLayerLongTransport => some (.DlmsCosem, 12#u8)
  | .CosemDataWithShortTransportLayer | .CosemApplicationLayerShortTransport => some (.DlmsCosem, 4#u8)
  | .ObisDataReservedLongTransportLayer | .ObisApplicationLayerReservedLongTransport => some (.Sml, 12#u8)
  | .ObisDataReservedShortTransportLayer | .ObisApplicationLayerReservedShortTransport => some (.Sml, 4#u8)
  | .TransportLayerLongReadoutToMeter | .TransportLayerLongMeterToReadout => some (.TransportOnly, 12#u8)
  | .TransportLayerShortMeterToReadout => some (.TransportOnly, 4#u8)
  | .TransportLayerCompactFrame => some (.RequestCompactFrame, 12#u8)
  | .TransportLayerFormatFrame => some (.RequestFormatFrame, 12#u8)
  | .NetworkLayerData => some (.NetworkLayer, 0#u8)
  | .FutureUse => some (.NetworkManagement, 12#u8)
  | .NetworkManagementApplication | .NetworkManagementDataReserved => some (.NetworkManagement, 0#u8)
  | .OmsApplication protocol _ width => some (protocol, width)
  | _ => none

def widen (width : U8) : Usize := Usize.ofNatCore width.val (by scalar_tac)

def start (width : U8) : Usize := Usize.ofNatCore (1 + width.val) (by scalar_tac)

private theorem cast_width (width : U8) : core.convert.num.FromUsizeU8.from width = widen width :=
  UScalar.eq_of_val_eq (core.convert.num.FromUsizeU8.from_val_eq width)

theorem route_exact (control : ControlInformation) (data : Slice U8)
    (routed : (protocolRoute control).isSome = true) :
    ∃ protocol width, protocolRoute control = some (protocol, width) ∧
      ApplicationMessage.proof_message_route control data = ok (.Ok (protocol, widen width)) := by
  cases control <;> simp_all [protocolRoute,
    ApplicationMessage.proof_message_route, cast_width, lift, widen]
  all_goals apply UScalar.eq_of_val_eq; rfl

private theorem addition (width : U8) : (1#usize + widen width : Result Usize) = ok (start width) := by
  have checked := Usize.add_spec (x := 1#usize) (y := widen width) (by simp [widen]; scalar_tac)
  cases ran : (1#usize + widen width : Result Usize) <;> simp_all [widen, start, spec_ok]
  exact UScalar.eq_of_val_eq (by assumption)

def wrap (message : ApplicationMessage) : Parsed UserDataBlock := .Ok (.ApplicationMessage message)

noncomputable def messageWith (decode : Slice U8 → Result (Parsed ApplicationPayload))
    (data : Slice U8) (ci : U8) (protocol : ApplicationProtocol) (width : U8) :
    Result (Parsed UserDataBlock) := do
  let decoded ← ProductionMessageTransport.header (widen width) (data.drop 1#usize) ci
  match decoded with
  | .Err error => ok (.Err error)
  | .Ok transport =>
    if (start width).val ≤ data.val.length then
      let content := data.drop (start width)
      let envelope : ApplicationMessage := ⟨ci, protocol, transport, none, none, content⟩
      if ProductionMessageTransport.protection transport then
        ok (wrap envelope)
      else
        let checked ← decode content
        match checked with
        | .Ok _ => ok (wrap envelope)
        | .Err error => ok (.Err error)
    else ok (.Err .InsufficientData)

noncomputable abbrev message (data : Slice U8) (ci : U8) (protocol : ApplicationProtocol) (width : U8) :
    Result (Parsed UserDataBlock) :=
  messageWith (ApplicationMessage.proof_message_payload protocol) data ci protocol width

theorem content_exact (data : Slice U8) (width : U8) :
    (data.drop (start width)).val = data.val.drop (1 + width.val) := by
  simp [Slice.drop, start]

attribute [local simp] core.option.Option.ok_or core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame.from

theorem worker_exact (data : Slice U8) (control : ControlInformation) (ci : U8) (tail : List U8)
    (bytes : data.val = ci :: tail) (routed : (protocolRoute control).isSome = true) :
    ∃ protocol width, protocolRoute control = some (protocol, width) ∧
      UserDataBlock.proof_dispatch_message data control = message data ci protocol width := by
  obtain ⟨protocol, width, row, selected⟩ := route_exact control data routed
  refine ⟨protocol, width, row, ?_⟩
  unfold UserDataBlock.proof_dispatch_message ApplicationMessage.parse message messageWith
  rw [selected]
  have suffix := ProductionMessage.drop_one data (by simp [bytes])
  have first : core.slice.Slice.first data = ok (some ci) := by
    change ok data.val.head? = _
    rw [bytes]
    rfl
  simp [core.slice.Slice.get, suffix, first, ProductionMessageTransport.header_exact]
  congr 1
  funext decoded
  cases decoded with
  | Err error => simp
  | Ok transport =>
    by_cases fits : (start width).val ≤ data.val.length
    · simp [addition, core.slice.index.SliceIndexRangeFromUsizeSlice.get, fits,
        ApplicationMessage.proof_accept_message, ProductionMessageTransport.protection_exact, wrap]
      cases ProductionMessageTransport.protection transport <;> simp
      congr 1
      funext checked
      cases checked <;> simp
    · simp [addition, core.slice.index.SliceIndexRangeFromUsizeSlice.get, fits]

theorem application_exact (data : Slice U8) (strict : Bool) (ci : U8) (tail : List U8)
    (control : ControlInformation) (bytes : data.val = ci :: tail) (ordinary : ci ≠ 0x90#u8)
    (selected : ProductionApplicationEntry.controlOutcome data ci = ok (.Ok control))
    (routed : (protocolRoute control).isSome = true) :
    ∃ protocol width, protocolRoute control = some (protocol, width) ∧
      (if strict then parse_application_layer_strict_afl data else parse_application_layer data) =
        message data ci protocol width := by
  obtain ⟨protocol, width, row, exactWorker⟩ := worker_exact data control ci tail bytes routed
  have dispatch : ProductionApplicationEntry.route data strict ci control =
      UserDataBlock.proof_dispatch_message data control := by
    cases control <;> first | rfl | contradiction
  refine ⟨protocol, width, row, ?_⟩
  have exactParse : UserDataBlock.parse data strict = message data ci protocol width := by
    rw [ProductionPublicDispatch.exact]
    simp [ProductionApplicationEntry.outcome, bytes, ordinary, selected, dispatch, exactWorker]
  cases strict <;> exact exactParse

def authenticated (outer : Slice U8) (parsed : Parsed UserDataBlock) : Parsed UserDataBlock :=
  match parsed with
  | .Err error => .Err error
  | .Ok block => ProductionAflFinish.attach outer block

#print axioms route_exact
#print axioms worker_exact

end ProductionWiredMessageExact
