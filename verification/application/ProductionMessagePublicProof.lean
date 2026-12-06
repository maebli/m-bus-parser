import ProductionMessageProof
import ProductionMessageDispatchProof
import ProductionMessageStdProof

open Aeneas Aeneas.Std Result m_bus_application_layer application_message m_bus_core
open ProductionApplicationEntry

namespace ProductionMessage

def expectedControl (ci : U8) : Option (ControlInformation × ApplicationProtocol) :=
  match ci with
  | 84#uscalar => some (.RequestSelectedApplication, .RequestSelectedApplication)
  | 92#uscalar => some (.SynchronizeSlave, .Synchronize)
  | 112#uscalar => some (.SendErrorStatus, .ApplicationError)
  | 113#uscalar => some (.SendAlarmStatus, .Alarm)
  | 102#uscalar => some (.OmsApplication .SelectedApplication .SlaveToMaster 0#u8, .SelectedApplication)
  | 129#uscalar => some (.NetworkLayerData, .NetworkLayer)
  | 131#uscalar => some (.NetworkManagementApplication, .NetworkManagement)
  | 137#uscalar => some (.NetworkManagementDataReserved, .NetworkManagement)
  | 145#uscalar => some (.HashProcedure 1#u8, .LegacyHashProcedure 1#u8)
  | 148#uscalar => some (.HashProcedure 4#u8, .LegacyHashProcedure 4#u8)
  | 149#uscalar => some (.HashProcedure 5#u8, .LegacyHashProcedure 5#u8)
  | 150#uscalar => some (.HashProcedure 6#u8, .LegacyHashProcedure 6#u8)
  | 151#uscalar => some (.HashProcedure 7#u8, .LegacyHashProcedure 7#u8)
  | 177#uscalar => some (.OutputRAMContent, .ReadRam)
  | 178#uscalar => some (.WriteRAMContent, .WriteRam)
  | 179#uscalar => some (.StartCalibrationTestMode, .StartCalibration)
  | 180#uscalar => some (.ReadEEPROM, .ReadEeprom)
  | 182#uscalar => some (.StartSoftwareTest, .StartSoftwareTest)
  | 184#uscalar => some (.SetBaudRate300, .SetBaudRate 300#u32)
  | 185#uscalar => some (.SetBaudRate600, .SetBaudRate 600#u32)
  | 186#uscalar => some (.SetBaudRate1200, .SetBaudRate 1200#u32)
  | 187#uscalar => some (.SetBaudRate2400, .SetBaudRate 2400#u32)
  | 188#uscalar => some (.SetBaudRate4800, .SetBaudRate 4800#u32)
  | 189#uscalar => some (.SetBaudRate9600, .SetBaudRate 9600#u32)
  | 190#uscalar => some (.SetBaudRate19200, .SetBaudRate 19200#u32)
  | 191#uscalar => some (.SetBaudRate38400, .SetBaudRate 38400#u32)
  | _ => none

theorem no_header_control_count :
    ((List.range 256).filter fun code =>
      (expectedControl (U8.ofNatCore (code % 256) (Nat.mod_lt _ (by decide)))).isSome).length = 26 := by
  decide

private theorem matched (data : Slice U8) (strict : Bool) (ci : U8)
    (control : ControlInformation) (protocol : ApplicationProtocol)
    (selected : expectedControl ci = some (control, protocol)) :
    ci ≠ 0x90#u8 ∧ Common protocol ∧
    controlOutcome data ci = ok (.Ok control) ∧
    ApplicationMessage.proof_message_route control data = ok (.Ok (protocol, 0#usize)) ∧
    route data strict ci control = UserDataBlock.proof_dispatch_message data control := by
  unfold expectedControl at selected
  split at selected <;> cases selected
  all_goals refine ⟨by decide, trivial, ?_, ?_, rfl⟩
  all_goals first
    | rfl
    | have zero : core.convert.num.FromUsizeU8.from 0#u8 = 0#usize :=
        UScalar.eq_of_val_eq (by simp [core.convert.num.FromUsizeU8.from_val_eq])
      simp [ApplicationMessage.proof_message_route, zero, lift]
    | change (ok _ >>= _) = _
      rw [bind_tc_ok]
      rfl

def wrapped : core.result.Result ApplicationMessage ApplicationLayerError → Output
  | .Err error => .Err error
  | .Ok message => .Ok (.ApplicationMessage message)

private theorem selected_no_header (data : Slice U8) (strict : Bool) (ci : U8)
    (control : ControlInformation) (protocol : ApplicationProtocol)
    (head : data.val.head? = some ci) (ordinary : ci ≠ 0x90#u8) (supported : Common protocol)
    (recognized : controlOutcome data ci = ok (.Ok control))
    (messageRoute : ApplicationMessage.proof_message_route control data = ok (.Ok (protocol, 0#usize)))
    (dispatchRoute : route data strict ci control = UserDataBlock.proof_dispatch_message data control) :
    (if strict then parse_application_layer_strict_afl data else parse_application_layer data) =
      ok (wrapped (noHeader protocol data)) := by
  have parsed := parse_no_header ProductionPublicDispatch.first_byte control protocol data supported messageRoute
  have dispatcher : (if strict then parse_application_layer_strict_afl data else parse_application_layer data) =
      ProductionApplicationEntry.outcome data strict := by
    cases strict
    · exact compatible_exact data (ProductionPublicDispatch.first_byte data)
        (ProductionPublicDispatch.authentication_marker data)
    · exact strict_afl_exact data (ProductionPublicDispatch.first_byte data)
        (ProductionPublicDispatch.authentication_marker data)
  rw [dispatcher]
  simp [outcome, head, ordinary, recognized, dispatchRoute, UserDataBlock.proof_dispatch_message, parsed]
  cases noHeader protocol data <;> rfl

theorem public_no_header (data : Slice U8) (strict : Bool) (ci : U8)
    (control : ControlInformation) (protocol : ApplicationProtocol)
    (head : data.val.head? = some ci)
    (selected : expectedControl ci = some (control, protocol)) :
    (if strict then parse_application_layer_strict_afl data else parse_application_layer data) =
      ok (wrapped (noHeader protocol data)) := by
  obtain ⟨ordinary, supported, recognized, messageRoute, dispatchRoute⟩ :=
    matched data strict ci control protocol selected
  exact selected_no_header data strict ci control protocol head ordinary supported recognized messageRoute dispatchRoute

theorem public_short_hash (data : Slice U8) (strict : Bool) (ci procedure : U8)
    (head : data.val.head? = some ci)
    (selector : (ci = 0x92#u8 ∧ procedure = 2#u8) ∨ (ci = 0x93#u8 ∧ procedure = 3#u8))
    (short : data.len < 5#usize) :
    (if strict then parse_application_layer_strict_afl data else parse_application_layer data) =
      ok (wrapped (noHeader (.LegacyHashProcedure procedure) data)) := by
  apply selected_no_header data strict ci (.HashProcedure procedure) (.LegacyHashProcedure procedure) head
  · rcases selector with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · trivial
  · rcases selector with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [controlOutcome, short] <;> rfl
  · rfl
  · rfl

theorem public_decode_unencrypted (message : ApplicationMessage)
    (clear : message.transport_header.is_encrypted = ok false) (supported : Common message.protocol) :
    message.decode = ok (commonPayload message.protocol message.payload) :=
  decode_unencrypted ProductionPublicDispatch.first_byte message clear supported

theorem public_decode_payload_unencrypted (message : ApplicationMessage) (payload : Slice U8)
    (clear : message.transport_header.is_encrypted = ok false) (supported : Common message.protocol) :
    message.decode_payload payload = ok (commonPayload message.protocol payload) :=
  decode_payload_unencrypted ProductionPublicDispatch.first_byte message payload clear supported

noncomputable def validatedFrame (ci : U8) (protocol : ApplicationProtocol) (payload : Slice U8) :
    Result (core.result.Result UserDataBlock ApplicationLayerError) := do
  let body := payload.drop 1#usize
  let decoded ← ApplicationMessage.proof_message_payload protocol body
  match decoded with
  | .Err error => ok (.Err error)
  | .Ok _ => ok (.Ok (.ApplicationMessage ⟨ci, protocol, .None, none, none, body⟩))

theorem validated_frame_from_wire (payload : Slice U8) (strict : Bool) (ci : U8)
    (protocol : ApplicationProtocol) (head : payload.val.head? = some ci)
    (selected : (ci = 0x69#u8 ∧ protocol = .Format) ∨ (ci = 0x79#u8 ∧ protocol = .Compact)) :
    (if strict then parse_application_layer_strict_afl payload else parse_application_layer payload) =
      validatedFrame ci protocol payload := by
  have dispatched :
      (if strict then parse_application_layer_strict_afl payload else parse_application_layer payload) =
        ProductionApplicationEntry.outcome payload strict := by
    cases strict
    · exact compatible_exact payload (ProductionPublicDispatch.first_byte payload)
        (ProductionPublicDispatch.authentication_marker payload)
    · exact strict_afl_exact payload (ProductionPublicDispatch.first_byte payload)
        (ProductionPublicDispatch.authentication_marker payload)
  have wire : 1 ≤ payload.val.length := by
    cases bytes : payload.val with
    | nil => simp [bytes] at head
    | cons => simp
  have routeFormat : controlOutcome payload 0x69#u8 = ok (.Ok .ApplicationLayerFormatFrameNoTransport) := rfl
  have routeCompact : controlOutcome payload 0x79#u8 = ok (.Ok .ApplicationLayerCompactFrameNoTransport) := rfl
  have first : m_bus_application_layer.core.slice.Slice.first payload = ok payload.val.head? :=
    ProductionPublicDispatch.first_byte payload
  rw [dispatched]
  clear dispatched
  rcases selected with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp_all [outcome, route, UserDataBlock.proof_dispatch_message, ApplicationMessage.parse,
      ApplicationMessage.proof_message_route, core.slice.Slice.get, drop_one payload wire,
      ApplicationMessage.proof_message_header, plus_zero, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, ApplicationMessage.proof_accept_message,
      TransportHeader.is_encrypted, TransportHeader.short_header, validatedFrame]
    congr 1
    funext result
    cases result <;> simp

#print axioms validated_frame_from_wire
#print axioms public_decode_unencrypted
#print axioms public_no_header
#print axioms public_short_hash
#print axioms no_header_control_count

inductive TransportFrame
  | shortFormat | longFormat | shortCompact

def TransportFrame.fields : TransportFrame → U8 × ControlInformation × ApplicationProtocol × Usize × Usize
  | .shortFormat => (0x6A#u8, .ApplicationLayerFormatFrameShortTransport, .Format, 4#usize, 5#usize)
  | .longFormat => (0x6B#u8, .ApplicationLayerFormatFrameLongTransport, .Format, 12#usize, 13#usize)
  | .shortCompact => (0x7B#u8, .ApplicationLayerCompactFrameShortTransport, .Compact, 4#usize, 5#usize)

private theorem plus_width (n last : Usize) (eq : 1 + n.val = last.val) :
    (1#usize + n : Result Usize) = ok last := by
  have bound := last.hmax
  have checked := Usize.add_spec (x := 1#usize) (y := n) (by scalar_tac)
  generalize evaluated : (1#usize + n : Result Usize) = result
  rw [evaluated] at checked
  cases result using Result.cases <;> simp_all
  exact UScalar.eq_of_val_eq (by omega)

noncomputable def transportOutcomeWith
    (parse : Usize → Slice U8 → U8 → Result (core.result.Result TransportHeader ApplicationLayerError))
    (encryption : TransportHeader → Result Bool)
    (wire : Slice U8) (frame : TransportFrame) : Result Output := do
  let (ci, _, protocol, width, start) := frame.fields
  let parsed ← parse width (wire.drop 1#usize) ci
  match parsed with
  | .Err error => ok (.Err error)
  | .Ok transport =>
    if start.val ≤ wire.val.length then
      let message : ApplicationMessage := ⟨ci, protocol, transport, none, none, wire.drop start⟩
      let encrypted ← encryption transport
      if encrypted then ok (.Ok (.ApplicationMessage message))
      else
        let checked ← ApplicationMessage.proof_message_payload protocol message.payload
        match checked with
        | .Err error => ok (.Err error)
        | .Ok _ => ok (.Ok (.ApplicationMessage message))
    else ok (.Err .InsufficientData)

noncomputable abbrev transportOutcome :=
  transportOutcomeWith ApplicationMessage.proof_message_header TransportHeader.is_encrypted

theorem transport_frame_from_wire (wire : Slice U8) (strict : Bool) (frame : TransportFrame)
    (head : wire.val.head? = some frame.fields.1) :
    (if strict then parse_application_layer_strict_afl wire else parse_application_layer wire) =
      transportOutcome wire frame := by
  have dispatched : (if strict then parse_application_layer_strict_afl wire else parse_application_layer wire) =
      ProductionApplicationEntry.outcome wire strict := by
    cases strict
    · exact compatible_exact wire (ProductionPublicDispatch.first_byte wire)
        (ProductionPublicDispatch.authentication_marker wire)
    · exact strict_afl_exact wire (ProductionPublicDispatch.first_byte wire)
        (ProductionPublicDispatch.authentication_marker wire)
  have first : m_bus_application_layer.core.slice.Slice.first wire = ok wire.val.head? :=
    ProductionPublicDispatch.first_byte wire
  have enough : 1 ≤ wire.val.length := by
    cases bytes : wire.val with
    | nil => simp [bytes] at head
    | cons => simp
  have added4 := plus_width 4#usize 5#usize rfl
  have added12 := plus_width 12#usize 13#usize rfl
  have recognized : controlOutcome wire frame.fields.1 = ok (.Ok frame.fields.2.1) := by cases frame <;> rfl
  rw [dispatched]
  cases frame <;> simp only [TransportFrame.fields] at head recognized
  all_goals
    simp [outcome, head, recognized, route, UserDataBlock.proof_dispatch_message, ApplicationMessage.parse,
      ApplicationMessage.proof_message_route, core.slice.Slice.get, drop_one wire enough, first,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, TransportFrame.fields, transportOutcome, transportOutcomeWith, added4, added12]
    congr 1
    funext parsed
    cases parsed <;> simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      core.slice.index.SliceIndexRangeFromUsizeSlice.get, ApplicationMessage.proof_accept_message]

    split <;> simp_all
    congr 1
    funext encrypted
    cases encrypted <;> simp
    congr 1
    funext checked
    cases checked <;> simp

#print axioms transport_frame_from_wire

end ProductionMessage
