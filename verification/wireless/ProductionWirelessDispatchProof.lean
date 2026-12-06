import WirelessDispatchRecordSelection
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result m_bus_parser mbus_data
open m_bus_parser.m_bus_application_layer m_bus_parser.m_bus_application_layer.extended_link_layer
open m_bus_parser.wireless_mbus_link_layer

namespace ProductionWirelessDispatch

def formatIControls : List U8 :=
  [0x47#u8, 0x00#u8, 0x10#u8, 0x20#u8, 0x30#u8, 0x01#u8, 0x11#u8, 0x21#u8, 0x31#u8]

def formatIIIControls : List U8 := formatIControls ++ [0x5B#u8, 0x7B#u8]

private theorem format_i_controls (control : U8) :
    format_i_control control = ok (formatIControls.contains control) := by
  obtain ⟨⟨n⟩⟩ := control
  change Fin 256 at n
  fin_cases n <;> rfl

private theorem format_iii_controls (control : U8) :
    format_iii_control control = ok (formatIIIControls.contains control) := by
  unfold format_iii_control
  rw [format_i_controls, bind_ok]
  obtain ⟨⟨n⟩⟩ := control
  change Fin 256 at n
  fin_cases n <;> rfl

def ellOnly (control : U8) (bytes : List U8) : Option EllFormat :=
  match bytes[0]? with
  | none => none
  | some byte =>
    match byte with
    | 140#8#uscalar =>
      if bytes.length = 3 ∧ formatIControls.contains control then some .FormatI else none
    | 142#8#uscalar =>
      if bytes.length = 11 ∧ formatIIIControls.contains control then some .FormatIII else none
    | _ => none

theorem ell_only_exact (control : U8) (data : Slice U8) :
    wireless_ell_only control data = ok (ellOnly control data.val) := by
  have length (n : Usize) : data.len = n ↔ data.val.length = n.val := by
    constructor
    · intro same
      simpa using congrArg UScalar.val same
    · intro same
      exact UScalar.eq_of_val_eq same
  unfold wireless_ell_only ellOnly
  simp [core.slice.Slice.get, core.slice.index.Usize.get, length,
    format_i_controls, format_iii_controls]
  split
  · simp_all
  · split <;> simp_all [ite_and]
    all_goals split <;> simp_all
    all_goals split <;> simp_all

export RootRecordSelection (selectedRecords records_exact)

theorem ell_body_size (control : U8) (bytes : List U8) (format : EllFormat)
    (selected : ellOnly control bytes = some format) :
    (format = .FormatI ∧ (bytes.drop 1).length = 2) ∨
      (format = .FormatIII ∧ (bytes.drop 1).length = 10) := by
  unfold ellOnly at selected
  split at selected
  · contradiction
  · split at selected
    · split at selected <;> simp_all
    · split at selected <;> simp_all
    · contradiction

private theorem ell_body_nonempty (control : U8) (bytes : List U8) (format : EllFormat)
    (selected : ellOnly control bytes = some format) : 1 ≤ bytes.length := by
  unfold ellOnly at selected
  split at selected
  · contradiction
  · split at selected
    · split at selected <;> simp_all
    · split at selected <;> simp_all
    · contradiction

abbrev Packet := MbusData WirelessFrame
abbrev AppResult := core.result.Result UserDataBlock m_bus_core.ApplicationLayerError

def packetOf (frame : WirelessFrame) (result : AppResult) : Packet :=
  match result with
  | .Ok block => ⟨frame, some block, selectedRecords block, none⟩
  | .Err error => ⟨frame, none, none, some error⟩

private theorem packet_exact (frame : WirelessFrame) (result : AppResult) :
    MbusDataAWirelessFrame.from_wireless_application frame result = ok (packetOf frame result) := by
  cases result <;> simp [MbusDataAWirelessFrame.from_wireless_application, records_exact, packetOf]

noncomputable def assemblyWith
    (parseEll : Slice U8 → EllFormat →
      Result (core.result.Result (ExtendedLinkLayer × Usize) m_bus_core.ApplicationLayerError))
    (frame : WirelessFrame) (strict : Bool) : Result Packet := do
  match ellOnly frame.control_field frame.data.val with
  | some format =>
    let decoded ← parseEll (frame.data.drop 1#usize) format
    match decoded with
    | .Ok (ell, _) => ok (packetOf frame (.Ok (.ExtendedLinkLayerOnly ell)))
    | .Err error => ok (packetOf frame (.Err error))
  | none =>
    let result ← if strict then parse_application_layer_strict_afl frame.data
      else parse_application_layer frame.data
    ok (packetOf frame result)

noncomputable abbrev assembly := assemblyWith ExtendedLinkLayer.parse

theorem dispatch_exact (frame : WirelessFrame) (strict : Bool) :
    MbusDataAWirelessFrame.from_wireless_frame_with frame strict = assembly frame strict := by
  unfold MbusDataAWirelessFrame.from_wireless_frame_with assembly assemblyWith
  rw [ell_only_exact, bind_ok]
  cases selected : ellOnly frame.control_field frame.data.val with
  | none => cases strict <;> simp [packet_exact]
  | some format =>
    unfold MbusDataAWirelessFrame.from_wireless_ell
    have fits := ell_body_nonempty frame.control_field frame.data.val format selected
    have inBounds : (1#usize).val ≤ frame.data.length := by simpa using fits
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
    rw [ite_eq_left inBounds, bind_ok]
    simp only [packet_exact]
    congr
    funext result
    cases result with
    | Err _ => rfl
    | Ok fields => cases fields; rfl

noncomputable abbrev legacy :=
  MbusDataAWirelessFrame.Insts.CoreConvertTryFromSharedASliceU8MbusError.try_from

noncomputable abbrev crcFree := MbusDataAWirelessFrame.from_crc_free

noncomputable abbrev strict := MbusDataAWirelessFrame.parse_strict_wireless_afl

noncomputable abbrev link :=
  WirelessFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from

def require (packet : Packet) : core.result.Result Packet MbusError :=
  match packet.application_error with
  | none => .Ok packet
  | some error => .Err (.ApplicationLayerError error)

private theorem require_exact (packet : Packet) :
    packet.require_application = ok (require packet) := by
  cases error : packet.application_error <;> simp [require, MbusData.require_application, error]

noncomputable def outcomeWith (assemble : WirelessFrame → Bool → Result Packet)
    (decode : Result (core.result.Result WirelessFrame FrameError)) (strict : Bool) :
    Result (core.result.Result Packet MbusError) := do
  let framed ← decode
  match framed with
  | .Err error => ok (.Err (.WirelessFrameError error))
  | .Ok frame =>
    let packet ← assemble frame strict
    if strict then ok (require packet) else ok (.Ok packet)

noncomputable abbrev outcome := outcomeWith assembly

theorem legacy_exact (data : Slice U8) : legacy data = outcome (link data) false := by
  unfold legacy MbusDataAWirelessFrame.Insts.CoreConvertTryFromSharedASliceU8MbusError.try_from outcome outcomeWith link
  congr
  funext result
  cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    MbusError.Insts.CoreConvertFromFrameError.from,
    MbusDataAWirelessFrame.from_wireless_frame, dispatch_exact]

theorem crc_free_exact (data : Slice U8) : crcFree data = outcome (WirelessFrame.from_crc_free data) false := by
  unfold crcFree MbusDataAWirelessFrame.from_crc_free outcome outcomeWith
  congr
  funext result
  cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    MbusError.Insts.CoreConvertFromFrameError.from,
    MbusDataAWirelessFrame.from_wireless_frame, dispatch_exact]

theorem strict_exact (data : Slice U8) : strict data = outcome (link data) true := by
  unfold strict MbusDataAWirelessFrame.parse_strict_wireless_afl outcome outcomeWith link
  congr
  funext result
  cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    MbusError.Insts.CoreConvertFromFrameError.from, dispatch_exact, require_exact]

#print axioms legacy_exact
#print axioms crc_free_exact
#print axioms strict_exact

#print axioms dispatch_exact
#print axioms ell_only_exact
#print axioms records_exact

end ProductionWirelessDispatch
