import WiredExactProof
import RootWirelessLinkProof
import RootAflApplicationProof
import RootShortTransportEntryProof
import RootLongTransportEntryProof
import RootApplicationEntryProof
import RootEllFormatTwoEntryProof
import RootFixedDataCompleteProof
import RootOmsCiEntryProof

open Aeneas Aeneas.Std Result WP m_bus_parser m_bus_parser.wired_mbus_link_layer
open m_bus_parser.m_bus_application_layer m_bus_parser.mbus_data

noncomputable section
namespace ParserProof

set_option maxHeartbeats 1000000

abbrev decodeApplication := UserDataBlock.Insts.CoreConvertTryFromSharedASliceU8ApplicationLayerError.try_from
abbrev parseWired := MbusDataAWiredFrame.Insts.CoreConvertTryFromSharedASliceU8MbusError.try_from
abbrev parseWireless := MbusDataAWirelessFrame.Insts.CoreConvertTryFromSharedASliceU8MbusError.try_from
abbrev wirelessLink := wireless_mbus_link_layer.WirelessFrame.Insts.CoreConvertTryFromSharedASliceU8FrameError.try_from
abbrev ApplicationResult := core.result.Result UserDataBlock m_bus_core.ApplicationLayerError

private def records : UserDataBlock → Option DataRecords
  | .VariableDataStructureWithLongTplHeader _ _ _ bytes
  | .VariableDataStructureWithShortTplHeader _ _ _ bytes
  | .VariableDataStructureWithoutTplHeader _ bytes => some ⟨0#usize, bytes, none⟩
  | _ => none

def assemble (frame : F) : Option ApplicationResult → MbusData F
  | none => ⟨frame, none, none, none⟩
  | some (.Err error) => ⟨frame, none, none, some error⟩
  | some (.Ok block) => ⟨frame, some block, records block, none⟩

private theorem assembly_correct (frame : F) (application : Option ApplicationResult) :
    MbusData.from_application frame application ⦃ result => result = assemble frame application ⦄ := by
  unfold MbusData.from_application
  cases application with
  | none => exact (spec_ok _).2 rfl
  | some outcome =>
    cases outcome with
    | Err error => exact (spec_ok _).2 rfl
    | Ok block =>
      cases block <;> simp [core.convert.IntoFrom.into,
        DataRecords.Insts.CoreConvertFromSharedASliceU8.from, DataRecords.new, spec_ok, assemble, records]

private theorem with_payload (frame : F) (payload : Slice U8) (P : ApplicationResult → Prop)
    (decoded : decodeApplication payload ⦃ P ⦄) :
    MbusData.from_payload frame (some payload) ⦃ result => ∃ block, P block ∧ result = assemble frame (some block) ⦄ := by
  unfold MbusData.from_payload
  dsimp only
  apply spec_bind decoded
  intro outcome post
  apply spec_mono (assembly_correct frame (some outcome))
  intro _ eq
  exact ⟨_, post, eq⟩

def wiredPayload : WiredFrame → Option (Slice U8)
  | .LongFrame _ _ payload | .ControlFrame _ _ payload => some payload
  | _ => none

private def applicationAgrees (P : Slice U8 → ApplicationResult → Prop) (frame : F) (payload : Option (Slice U8))
    (actual : MbusData F) : Prop :=
  match payload with
  | none => actual = assemble frame none
  | some bytes => ∃ block, P bytes block ∧ actual = assemble frame (some block)

def wiredAgrees (P : Slice U8 → ApplicationResult → Prop) (wire : List U8) :
    core.result.Result (MbusData WiredFrame) MbusError → Prop
  | .Err (.FrameError error) => (WiredFrames.predict wire).agrees (.Err error)
  | .Err _ => False
  | .Ok actual => (WiredFrames.predict wire).agrees (.Ok actual.frame) ∧
      applicationAgrees P actual.frame (wiredPayload actual.frame) actual

theorem wired_correct (data : Slice U8) (P : Slice U8 → ApplicationResult → Prop)
    (application : ∀ frame bytes, (WiredFrames.predict data.val).agrees (.Ok frame) →
      wiredPayload frame = some bytes → decodeApplication bytes ⦃ P bytes ⦄) :
    parseWired data ⦃ wiredAgrees P data.val ⦄ := by
  unfold parseWired MbusDataAWiredFrame.Insts.CoreConvertTryFromSharedASliceU8MbusError.try_from
  apply spec_bind (WiredFrames.parse_correct data)
  intro outcome predicted
  cases outcome with
  | Err error => exact (spec_ok _).2 predicted
  | Ok frame =>
    cases frame with
    | SingleCharacter c => exact (by simpa [MbusData.from_payload, MbusData.from_application, spec_ok, wiredAgrees, applicationAgrees, assemble, wiredPayload] using predicted)
    | ShortFrame f a => exact (by simpa [MbusData.from_payload, MbusData.from_application, spec_ok, wiredAgrees, applicationAgrees, assemble, wiredPayload] using predicted)
    | LongFrame f a bytes | ControlFrame f a bytes =>
      apply spec_bind (with_payload _ bytes (P bytes) (application _ bytes predicted rfl))
      rintro _ ⟨block, post, rfl⟩
      cases block <;> exact (spec_ok _).2 ⟨predicted, _, post, rfl⟩

theorem wired_link_error (data : Slice U8) (error : m_bus_core.FrameError)
    (invalid : (WiredFrames.predict data.val).agrees (.Err error)) :
    parseWired data ⦃ result => result = .Err (.FrameError error) ⦄ := by
  unfold parseWired MbusDataAWiredFrame.Insts.CoreConvertTryFromSharedASliceU8MbusError.try_from
  apply spec_bind (WiredFrames.parse_exact data)
  intro outcome unique
  rw [← (unique _).mp invalid]
  exact (spec_ok _).2 rfl

theorem wired_acknowledgement (data : Slice U8) (tail : List U8)
    (wire : data.val = 229#u8 :: tail) :
    parseWired data ⦃ result => result = .Ok (assemble (.SingleCharacter 229#u8) none) ⦄ := by
  unfold parseWired MbusDataAWiredFrame.Insts.CoreConvertTryFromSharedASliceU8MbusError.try_from
  apply spec_bind (WiredFrames.acknowledgement_prefix data tail wire)
  rintro _ rfl
  simp [MbusData.from_payload, MbusData.from_application, assemble, spec_ok]

theorem wired_short_frame (data : Slice U8) (function : m_bus_core.Function) (address : Address)
    (accepted : (WiredFrames.predict data.val).agrees (.Ok (.ShortFrame function address))) :
    parseWired data ⦃ result => result = .Ok (assemble (.ShortFrame function address) none) ⦄ := by
  unfold parseWired MbusDataAWiredFrame.Insts.CoreConvertTryFromSharedASliceU8MbusError.try_from
  apply spec_bind (WiredFrames.parse_exact data)
  intro outcome unique
  rw [← (unique _).mp accepted]
  simp [MbusData.from_payload, MbusData.from_application, assemble, spec_ok]

private theorem wired_compatible_payload (data payload : Slice U8) (frame : WiredFrame)
    (P : ApplicationResult → Prop) (admitted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some payload) (decoded : decodeApplication payload ⦃ P ⦄) :
    parseWired data ⦃ outcome => ∃ block, P block ∧ outcome = .Ok (assemble frame (some block)) ⦄ := by
  unfold parseWired MbusDataAWiredFrame.Insts.CoreConvertTryFromSharedASliceU8MbusError.try_from
  apply spec_bind (WiredFrames.parse_exact data)
  intro outcome unique
  rw [← (unique _).mp admitted]
  cases frame <;> simp [wiredPayload] at hasPayload
  all_goals
    subst payload
    apply spec_bind (with_payload _ _ P decoded)
    rintro _ ⟨block, valid, rfl⟩
    exact (spec_ok _).2 ⟨block, valid, rfl⟩

theorem wired_application_error (data payload : Slice U8) (frame : WiredFrame) (error : m_bus_core.ApplicationLayerError)
    (accepted : (WiredFrames.predict data.val).agrees (.Ok frame)) (hasPayload : wiredPayload frame = some payload)
    (failed : decodeApplication payload ⦃ result => result = .Err error ⦄) :
    parseWired data ⦃ result => result = .Ok ⟨frame, none, none, some error⟩ ⦄ := by
  apply spec_mono (wired_compatible_payload data payload frame _ accepted hasPayload failed)
  rintro _ ⟨_, rfl, rfl⟩
  rfl

def wirelessAgrees (link : core.result.Result wireless_mbus_link_layer.WirelessFrame
    wireless_mbus_link_layer.FrameError → Prop) (application : Slice U8 → ApplicationResult → Prop) :
    core.result.Result (MbusData wireless_mbus_link_layer.WirelessFrame) MbusError → Prop
  | .Err (.WirelessFrameError error) => link (.Err error)
  | .Err _ => False
  | .Ok actual => link (.Ok actual.frame) ∧ applicationAgrees application actual.frame (some actual.frame.data) actual

theorem wireless_correct (data : Slice U8) (link : core.result.Result wireless_mbus_link_layer.WirelessFrame
    wireless_mbus_link_layer.FrameError → Prop) (P : Slice U8 → ApplicationResult → Prop)
    (frameDecoded : wirelessLink data ⦃ link ⦄)
    (application : ∀ frame, link (.Ok frame) → decodeApplication frame.data ⦃ P frame.data ⦄) :
    parseWireless data ⦃ wirelessAgrees link P ⦄ := by
  unfold parseWireless MbusDataAWirelessFrame.Insts.CoreConvertTryFromSharedASliceU8MbusError.try_from
  apply spec_bind frameDecoded
  intro outcome valid
  cases outcome with
  | Err error =>
    simpa [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      MbusError.Insts.CoreConvertFromFrameError.from, spec_ok, wirelessAgrees] using valid
  | Ok frame =>
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_bind (with_payload frame frame.data (P frame.data) (application frame valid))
    rintro _ ⟨block, post, rfl⟩
    cases block <;> exact (spec_ok _).2 ⟨valid, _, post, rfl⟩

abbrev parseStrictWired := MbusDataAWiredFrame.parse_strict_afl
abbrev parseStrictWireless := MbusDataAWirelessFrame.parse_strict_afl
abbrev decodeStrictApplication := parse_application_layer_strict_afl

def assembleStrict (frame : F) :
    ApplicationResult → core.result.Result (MbusData F) MbusError
  | .Err error => .Err (.ApplicationLayerError error)
  | .Ok block => .Ok (assemble frame (some (.Ok block)))

private theorem with_strict_payload (frame : F) (payload : Slice U8) (P : ApplicationResult → Prop)
    (decoded : decodeStrictApplication payload ⦃ P ⦄) :
    MbusData.from_strict_payload frame (some payload)
      ⦃ result => ∃ block, P block ∧ result = assembleStrict frame block ⦄ := by
  unfold MbusData.from_strict_payload
  dsimp only
  apply spec_bind decoded
  intro outcome post
  cases outcome with
  | Err error => exact (spec_ok _).2 ⟨_, post, rfl⟩
  | Ok block =>
    apply spec_bind (assembly_correct frame (some (.Ok block)))
    rintro _ rfl
    exact (spec_ok _).2 ⟨_, post, rfl⟩

theorem wired_strict_payload (data payload : Slice U8) (frame : WiredFrame)
    (P : ApplicationResult → Prop)
    (accepted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some payload)
    (decoded : decodeStrictApplication payload ⦃ P ⦄) :
    parseStrictWired data ⦃ result => ∃ block, P block ∧ result = assembleStrict frame block ⦄ := by
  unfold parseStrictWired MbusDataAWiredFrame.parse_strict_afl
  apply spec_bind (WiredFrames.parse_exact data)
  intro outcome unique
  rw [← (unique _).mp accepted]
  cases frame <;> simp [wiredPayload] at hasPayload
  all_goals
    subst payload
    exact with_strict_payload _ _ P decoded

theorem wired_strict_application_error (data payload : Slice U8) (frame : WiredFrame)
    (error : m_bus_core.ApplicationLayerError)
    (accepted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some payload)
    (failed : decodeStrictApplication payload ⦃ result => result = .Err error ⦄) :
    parseStrictWired data ⦃ result => result = .Err (.ApplicationLayerError error) ⦄ := by
  apply spec_mono (wired_strict_payload data payload frame _ accepted hasPayload failed)
  rintro _ ⟨_, rfl, rfl⟩
  rfl

theorem wired_strict_link_error (data : Slice U8) (error : m_bus_core.FrameError)
    (invalid : (WiredFrames.predict data.val).agrees (.Err error)) :
    parseStrictWired data ⦃ result => result = .Err (.FrameError error) ⦄ := by
  unfold parseStrictWired MbusDataAWiredFrame.parse_strict_afl
  apply spec_bind (WiredFrames.parse_exact data)
  intro outcome unique
  rw [← (unique _).mp invalid]
  exact (spec_ok _).2 rfl

theorem wired_strict_acknowledgement (data : Slice U8) (tail : List U8)
    (wire : data.val = 229#u8 :: tail) :
    parseStrictWired data ⦃ result => result = .Ok (assemble (.SingleCharacter 229#u8) none) ⦄ := by
  unfold parseStrictWired MbusDataAWiredFrame.parse_strict_afl
  apply spec_bind (WiredFrames.acknowledgement_prefix data tail wire)
  rintro _ rfl
  simp [MbusData.from_strict_payload, MbusData.from_application, assemble, spec_ok]

theorem wireless_strict_payload (data : Slice U8) (frame : wireless_mbus_link_layer.WirelessFrame)
    (P : ApplicationResult → Prop)
    (frameDecoded : wirelessLink data ⦃ result => result = .Ok frame ⦄)
    (decoded : decodeStrictApplication frame.data ⦃ P ⦄) :
    parseStrictWireless data ⦃ result => ∃ block, P block ∧ result = assembleStrict frame block ⦄ := by
  unfold parseStrictWireless MbusDataAWirelessFrame.parse_strict_afl
  apply spec_bind frameDecoded
  rintro _ rfl
  simpa [core.result.Result.Insts.CoreOpsTry.branch] using with_strict_payload frame frame.data P decoded

theorem wireless_strict_application_error (data : Slice U8) (frame : wireless_mbus_link_layer.WirelessFrame)
    (error : m_bus_core.ApplicationLayerError)
    (frameDecoded : wirelessLink data ⦃ result => result = .Ok frame ⦄)
    (failed : decodeStrictApplication frame.data ⦃ result => result = .Err error ⦄) :
    parseStrictWireless data ⦃ result => result = .Err (.ApplicationLayerError error) ⦄ := by
  apply spec_mono (wireless_strict_payload data frame _ frameDecoded failed)
  rintro _ ⟨_, rfl, rfl⟩
  rfl

theorem wireless_strict_link_error (data : Slice U8) (error : wireless_mbus_link_layer.FrameError)
    (frameDecoded : wirelessLink data ⦃ result => result = .Err error ⦄) :
    parseStrictWireless data ⦃ result => result = .Err (.WirelessFrameError error) ⦄ := by
  unfold parseStrictWireless MbusDataAWirelessFrame.parse_strict_afl
  apply spec_bind frameDecoded
  rintro _ rfl
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    MbusError.Insts.CoreConvertFromFrameError.from, spec_ok]

theorem wireless_root_correct (data : Slice U8) (P : Slice U8 → ApplicationResult → Prop)
    (application : ∀ frame, WirelessLink.agrees data.val (.Ok frame) →
      decodeApplication frame.data ⦃ P frame.data ⦄) :
    parseWireless data ⦃ wirelessAgrees (WirelessLink.agrees data.val) P ⦄ :=
  wireless_correct data _ P (WirelessLink.wireless_link_correct data) application

def wirelessStrictAgrees (wire : List U8) (P : Slice U8 → ApplicationResult → Prop) :
    core.result.Result (MbusData wireless_mbus_link_layer.WirelessFrame) MbusError → Prop
  | .Err (.WirelessFrameError error) => WirelessLink.agrees wire (.Err error)
  | .Err (.ApplicationLayerError error) =>
    ∃ frame, WirelessLink.agrees wire (.Ok frame) ∧ P frame.data (.Err error)
  | .Err _ => False
  | .Ok actual =>
    WirelessLink.agrees wire (.Ok actual.frame) ∧
      ∃ block, P actual.frame.data (.Ok block) ∧ actual = assemble actual.frame (some (.Ok block))

theorem wireless_strict_root_correct (data : Slice U8) (P : Slice U8 → ApplicationResult → Prop)
    (application : ∀ frame, WirelessLink.agrees data.val (.Ok frame) →
      decodeStrictApplication frame.data ⦃ P frame.data ⦄) :
    parseStrictWireless data ⦃ wirelessStrictAgrees data.val P ⦄ := by
  unfold parseStrictWireless MbusDataAWirelessFrame.parse_strict_afl
  apply spec_bind (WirelessLink.wireless_link_correct data)
  intro outcome valid
  cases outcome with
  | Err error =>
    simpa [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      MbusError.Insts.CoreConvertFromFrameError.from, spec_ok, wirelessStrictAgrees] using valid
  | Ok frame =>
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_mono (with_strict_payload frame frame.data (P frame.data) (application frame valid))
    rintro _ ⟨block, post, rfl⟩
    cases block with
    | Err error => exact ⟨frame, valid, post⟩
    | Ok block =>
      change WirelessLink.agrees data.val (.Ok frame) ∧
        ∃ result, P frame.data (.Ok result) ∧
          assemble frame (some (.Ok block)) = assemble frame (some (.Ok result))
      exact ⟨valid, block, post, rfl⟩

def aflLengthError : m_bus_core.ApplicationLayerError :=
  .InvalidPayload (toStr "AFL message length")

def hasForbiddenAflLength (bytes : List U8) : Prop :=
  (∃ tail, bytes = 0x90#u8 :: tail) ∧
    ∃ header length, AflHeaderProof.expected bytes = .Ok header ∧ header.messageLength = some length

private theorem strict_afl_length_error (payload : Slice U8) (forbidden : hasForbiddenAflLength payload.val) :
    decodeStrictApplication payload ⦃ outcome => outcome = .Err aflLengthError ⦄ := by
  rcases forbidden with ⟨⟨tail, wire⟩, header, length, compatible, present⟩
  rw [decodeStrictApplication, ApplicationEntry.strict_afl_rejects_message_length payload tail wire header length
    compatible present]
  exact (spec_ok _).2 rfl

theorem wired_strict_rejects_afl_message_length (data payload : Slice U8) (frame : WiredFrame)
    (accepted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some payload)
    (forbidden : hasForbiddenAflLength payload.val) :
    parseStrictWired data ⦃ outcome => outcome = .Err (.ApplicationLayerError aflLengthError) ⦄ :=
  wired_strict_application_error data payload frame aflLengthError accepted hasPayload
    (strict_afl_length_error payload forbidden)

theorem wireless_link_rejection (data : Slice U8) (error : wireless_mbus_link_layer.FrameError)
    (rejected : WirelessLink.agrees data.val (.Err error)) :
    (parseWireless data ⦃ result => result = .Err (.WirelessFrameError error) ⦄) ∧
    (parseStrictWireless data ⦃ result => result = .Err (.WirelessFrameError error) ⦄) := by
  have link := (WirelessLink.wireless_link_exact data _).2 rejected
  constructor
  · unfold parseWireless MbusDataAWirelessFrame.Insts.CoreConvertTryFromSharedASliceU8MbusError.try_from
    simp [link, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, MbusError.Insts.CoreConvertFromFrameError.from]
  · apply wireless_strict_link_error
    rw [wirelessLink, link]
    exact (spec_ok _).2 rfl

#print axioms wireless_link_rejection

private theorem wireless_compatible_admitted_payload (data : Slice U8)
    (frame : wireless_mbus_link_layer.WirelessFrame) (P : ApplicationResult → Prop)
    (admitted : WirelessLink.agrees data.val (.Ok frame)) (decoded : decodeApplication frame.data ⦃ P ⦄) :
    parseWireless data ⦃ outcome => ∃ block, P block ∧ outcome = .Ok (assemble frame (some block)) ⦄ := by
  unfold parseWireless MbusDataAWirelessFrame.Insts.CoreConvertTryFromSharedASliceU8MbusError.try_from
  rw [(WirelessLink.wireless_link_exact data _).2 admitted]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (with_payload frame frame.data P decoded)
  rintro _ ⟨block, accepted, rfl⟩
  exact (spec_ok _).2 ⟨block, accepted, rfl⟩

private theorem wireless_strict_admitted_payload (data : Slice U8)
    (frame : wireless_mbus_link_layer.WirelessFrame) (P : ApplicationResult → Prop)
    (admitted : WirelessLink.agrees data.val (.Ok frame)) (decoded : decodeStrictApplication frame.data ⦃ P ⦄) :
    parseStrictWireless data ⦃ outcome => ∃ block, P block ∧ outcome = assembleStrict frame block ⦄ :=
  wireless_strict_payload data frame P
    (by rw [wirelessLink, (WirelessLink.wireless_link_exact data _).2 admitted]; exact (spec_ok _).2 rfl) decoded

private theorem wireless_strict_admitted_application_error (data : Slice U8)
    (frame : wireless_mbus_link_layer.WirelessFrame) (error : m_bus_core.ApplicationLayerError)
    (accepted : WirelessLink.agrees data.val (.Ok frame))
    (failed : decodeStrictApplication frame.data ⦃ outcome => outcome = .Err error ⦄) :
    parseStrictWireless data ⦃ outcome => outcome = .Err (.ApplicationLayerError error) ⦄ := by
  apply spec_mono (wireless_strict_admitted_payload data frame _ accepted failed)
  rintro _ ⟨_, rfl, rfl⟩
  rfl

theorem wired_invalid_ci (data input : Slice U8) (frame : WiredFrame) (byte : U8) (tail : List U8)
    (admitted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some input) (wire : input.val = byte :: tail)
    (unknown : ¬ ApplicationEntry.knownControl byte) :
    (parseWired data ⦃ result => result = .Ok ⟨frame, none, none, some (.InvalidControlInformation byte)⟩ ⦄) ∧
    (parseStrictWired data ⦃ result => result = .Err (.ApplicationLayerError (.InvalidControlInformation byte)) ⦄) := by
  constructor
  · apply wired_application_error data input frame _ admitted hasPayload
    change ApplicationEntry.parse input ⦃ result => result = .Err (.InvalidControlInformation byte) ⦄
    rw [ApplicationEntry.invalid_control_correct input byte tail wire unknown]
    exact (spec_ok _).2 rfl
  · apply wired_strict_application_error data input frame _ admitted hasPayload
    rw [decodeStrictApplication, parse_application_layer_strict_afl,
      ApplicationEntry.invalid_control_mode input byte tail true wire unknown]
    exact (spec_ok _).2 rfl

theorem wireless_invalid_ci (data : Slice U8) (frame : wireless_mbus_link_layer.WirelessFrame)
    (byte : U8) (tail : List U8) (admitted : WirelessLink.agrees data.val (.Ok frame))
    (wire : frame.data.val = byte :: tail) (unknown : ¬ ApplicationEntry.knownControl byte) :
    (parseWireless data ⦃ result => result = .Ok ⟨frame, none, none, some (.InvalidControlInformation byte)⟩ ⦄) ∧
    (parseStrictWireless data ⦃ result => result = .Err (.ApplicationLayerError (.InvalidControlInformation byte)) ⦄) := by
  constructor
  · have rejected : decodeApplication frame.data ⦃ result => result = .Err (.InvalidControlInformation byte) ⦄ := by
      change ApplicationEntry.parse frame.data ⦃ result => result = .Err (.InvalidControlInformation byte) ⦄
      rw [ApplicationEntry.invalid_control_correct frame.data byte tail wire unknown]
      exact (spec_ok _).2 rfl
    apply spec_mono (wireless_compatible_admitted_payload data frame _ admitted rejected)
    rintro _ ⟨_, rfl, rfl⟩
    rfl
  · apply wireless_strict_admitted_application_error data frame _ admitted
    rw [decodeStrictApplication, parse_application_layer_strict_afl,
      ApplicationEntry.invalid_control_mode frame.data byte tail true wire unknown]
    exact (spec_ok _).2 rfl

theorem wired_missing_oms_ci (data input : Slice U8) (frame : WiredFrame) (byte : U8) (tail : List U8)
    (admitted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some input) (wire : input.val = byte :: tail)
    (missing : byte.val ∈ OmsCiTable.missing .wired) :
    (parseWired data ⦃ result => result = .Ok ⟨frame, none, none, some (.InvalidControlInformation byte)⟩ ⦄) ∧
    (parseStrictWired data ⦃ result => result = .Err (.ApplicationLayerError (.InvalidControlInformation byte)) ⦄) :=
  wired_invalid_ci data input frame byte tail admitted hasPayload wire (OmsCiEntry.unknown_of_missing .wired byte missing)

theorem wireless_missing_oms_ci (data : Slice U8) (frame : wireless_mbus_link_layer.WirelessFrame)
    (byte : U8) (tail : List U8) (admitted : WirelessLink.agrees data.val (.Ok frame))
    (wire : frame.data.val = byte :: tail) (missing : byte.val ∈ OmsCiTable.missing .wirelessModeC) :
    (parseWireless data ⦃ result => result = .Ok ⟨frame, none, none, some (.InvalidControlInformation byte)⟩ ⦄) ∧
    (parseStrictWireless data ⦃ result => result = .Err (.ApplicationLayerError (.InvalidControlInformation byte)) ⦄) :=
  wireless_invalid_ci data frame byte tail admitted wire (OmsCiEntry.unknown_of_missing .wirelessModeC byte missing)

#print axioms wired_missing_oms_ci
#print axioms wireless_missing_oms_ci

private theorem compatible_afl_model_header_error (input : Slice U8) (tail : List U8)
    (wire : input.val = 0x90#u8 :: tail) (error : m_bus_core.ApplicationLayerError)
    (decoded : AflHeaderProof.expected input.val = .Err error) :
    decodeApplication input ⦃ result => result = .Err error ⦄ := by
  rw [decodeApplication, ApplicationEntry.compatible_afl_header_error input tail wire error decoded]
  exact (spec_ok _).2 rfl

private theorem strict_afl_model_header_error (input : Slice U8) (tail : List U8)
    (wire : input.val = 0x90#u8 :: tail) (error : m_bus_core.ApplicationLayerError)
    (decoded : AflHeaderProof.expected input.val = .Err error) :
    decodeStrictApplication input ⦃ result => result = .Err error ⦄ := by
  rw [decodeStrictApplication, ApplicationEntry.strict_afl_preserves_compatible_header_error
    input tail wire error decoded]
  exact (spec_ok _).2 rfl

theorem wired_compatible_afl_header_error (data input : Slice U8) (frame : WiredFrame)
    (tail : List U8) (error : m_bus_core.ApplicationLayerError)
    (admitted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some input) (wire : input.val = 0x90#u8 :: tail)
    (decoded : AflHeaderProof.expected input.val = .Err error) :
    parseWired data ⦃ result => result = .Ok ⟨frame, none, none, some error⟩ ⦄ :=
  wired_application_error data input frame error admitted hasPayload
    (compatible_afl_model_header_error input tail wire error decoded)

theorem wireless_compatible_afl_header_error (data : Slice U8) (frame : wireless_mbus_link_layer.WirelessFrame)
    (tail : List U8) (error : m_bus_core.ApplicationLayerError)
    (admitted : WirelessLink.agrees data.val (.Ok frame)) (wire : frame.data.val = 0x90#u8 :: tail)
    (decoded : AflHeaderProof.expected frame.data.val = .Err error) :
    parseWireless data ⦃ result => result = .Ok ⟨frame, none, none, some error⟩ ⦄ := by
  apply spec_mono (wireless_compatible_admitted_payload data frame _ admitted
    (compatible_afl_model_header_error frame.data tail wire error decoded))
  rintro _ ⟨_, rfl, rfl⟩
  rfl

theorem wired_strict_afl_header_error (data input : Slice U8) (frame : WiredFrame)
    (tail : List U8) (error : m_bus_core.ApplicationLayerError)
    (admitted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some input) (wire : input.val = 0x90#u8 :: tail)
    (decoded : AflHeaderProof.expected input.val = .Err error) :
    parseStrictWired data ⦃ result => result = .Err (.ApplicationLayerError error) ⦄ :=
  wired_strict_application_error data input frame error admitted hasPayload
    (strict_afl_model_header_error input tail wire error decoded)

theorem wireless_strict_afl_header_error (data : Slice U8) (frame : wireless_mbus_link_layer.WirelessFrame)
    (tail : List U8) (error : m_bus_core.ApplicationLayerError)
    (admitted : WirelessLink.agrees data.val (.Ok frame)) (wire : frame.data.val = 0x90#u8 :: tail)
    (decoded : AflHeaderProof.expected frame.data.val = .Err error) :
    parseStrictWireless data ⦃ result => result = .Err (.ApplicationLayerError error) ⦄ :=
  wireless_strict_admitted_application_error data frame error admitted
    (strict_afl_model_header_error frame.data tail wire error decoded)

#print axioms wired_compatible_afl_header_error
#print axioms wireless_compatible_afl_header_error
#print axioms wired_strict_afl_header_error
#print axioms wireless_strict_afl_header_error

def nestedEllFrameAgrees (admitted : F → Prop) (third : Bool) (outerHeader payload : List U8)
    (outcome : core.result.Result (MbusData F) MbusError) : Prop :=
  ∃ (frame : F) (ell : extended_link_layer.ExtendedLinkLayer) (size : Usize) (bytes : Slice U8),
    admitted frame ∧
    ExtendedLinkProof.expected (ApplicationEntry.ellNestedFormat third) outerHeader = .Ok (ell, size) ∧
    size.val = outerHeader.length ∧ bytes.val = payload ∧
    outcome = .Ok ⟨frame, some (.VariableDataStructureWithoutTplHeader (some ell) bytes),
      some ⟨0#usize, bytes, none⟩, none⟩

private theorem assemble_nested_ell (admitted : F → Prop) (frame : F) (third : Bool)
    (outerHeader payload : List U8) (decoded : ApplicationResult) (valid : admitted frame)
    (accepted : ApplicationEntry.ellNoTransportOutcome third outerHeader payload decoded) :
    nestedEllFrameAgrees admitted third outerHeader payload (assembleStrict frame decoded) := by
  obtain ⟨ell, size, outer, count, bytes, samePayload, rfl⟩ := accepted
  exact ⟨frame, ell, size, bytes, valid, outer, count, samePayload, rfl⟩

theorem wired_strict_nested_ell_accepted (data input : Slice U8) (frame : WiredFrame)
    (third : Bool) (outerHeader tail : List U8) (ci : U8) (payload : List U8)
    (admitted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some input)
    (wire : input.val = ApplicationEntry.ellNestedCi third :: (outerHeader ++ tail))
    (width : outerHeader.length = if third then 10 else 2)
    (control : ci = 0x51#u8 ∨ ci = 0x78#u8)
    (nested : ApplicationEntry.EllChainEndingAt (ci :: payload) tail) :
    parseStrictWired data ⦃ nestedEllFrameAgrees (· = frame) third outerHeader payload ⦄ := by
  apply spec_mono (wired_strict_payload data input frame _ admitted hasPayload
    (ApplicationEntry.ell_strict_no_transport_chain input third outerHeader tail wire width ci payload control nested))
  rintro _ ⟨decoded, accepted, rfl⟩
  exact assemble_nested_ell (· = frame) frame third outerHeader payload decoded rfl accepted

theorem wireless_strict_nested_ell_accepted (data : Slice U8)
    (frame : wireless_mbus_link_layer.WirelessFrame)
    (third : Bool) (outerHeader tail : List U8) (ci : U8) (payload : List U8)
    (admitted : WirelessLink.agrees data.val (.Ok frame))
    (wire : frame.data.val = ApplicationEntry.ellNestedCi third :: (outerHeader ++ tail))
    (width : outerHeader.length = if third then 10 else 2)
    (control : ci = 0x51#u8 ∨ ci = 0x78#u8)
    (nested : ApplicationEntry.EllChainEndingAt (ci :: payload) tail) :
    parseStrictWireless data
      ⦃ nestedEllFrameAgrees (· = frame) third outerHeader payload ⦄ := by
  apply spec_mono (wireless_strict_admitted_payload data frame _ admitted
    (ApplicationEntry.ell_strict_no_transport_chain frame.data third outerHeader tail wire width ci payload control nested))
  rintro _ ⟨decoded, accepted, rfl⟩
  exact assemble_nested_ell _ frame third outerHeader payload decoded rfl accepted

private theorem compatible_nested_ell (admitted : F → Prop) (frame : F) (third : Bool)
    (outerHeader payload : List U8) (decoded : ApplicationResult) (valid : admitted frame)
    (accepted : ApplicationEntry.ellNoTransportOutcome third outerHeader payload decoded) :
    nestedEllFrameAgrees admitted third outerHeader payload (.Ok (assemble frame (some decoded))) := by
  obtain ⟨ell, size, outer, count, bytes, samePayload, rfl⟩ := accepted
  exact ⟨frame, ell, size, bytes, valid, outer, count, samePayload, rfl⟩

theorem wired_compatible_nested_ell_accepted (data input : Slice U8) (frame : WiredFrame)
    (third : Bool) (outerHeader tail : List U8) (ci : U8) (payload : List U8)
    (admitted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some input)
    (wire : input.val = ApplicationEntry.ellNestedCi third :: (outerHeader ++ tail))
    (width : outerHeader.length = if third then 10 else 2)
    (control : ci = 0x51#u8 ∨ ci = 0x78#u8)
    (nested : ApplicationEntry.EllChainEndingAt (ci :: payload) tail) :
    parseWired data ⦃ nestedEllFrameAgrees (· = frame) third outerHeader payload ⦄ := by
  have decoded := ApplicationEntry.ell_compatible_no_transport_chain input third outerHeader tail wire width
    ci payload control nested
  apply spec_mono (wired_compatible_payload data input frame _ admitted hasPayload decoded)
  rintro _ ⟨block, valid, rfl⟩
  exact compatible_nested_ell _ frame third outerHeader payload block rfl valid

theorem wireless_compatible_nested_ell_accepted (data : Slice U8)
    (frame : wireless_mbus_link_layer.WirelessFrame)
    (third : Bool) (outerHeader tail : List U8) (ci : U8) (payload : List U8)
    (admitted : WirelessLink.agrees data.val (.Ok frame))
    (wire : frame.data.val = ApplicationEntry.ellNestedCi third :: (outerHeader ++ tail))
    (width : outerHeader.length = if third then 10 else 2)
    (control : ci = 0x51#u8 ∨ ci = 0x78#u8)
    (nested : ApplicationEntry.EllChainEndingAt (ci :: payload) tail) :
    parseWireless data
      ⦃ nestedEllFrameAgrees (· = frame) third outerHeader payload ⦄ := by
  apply spec_mono (wireless_compatible_admitted_payload data frame _ admitted
    (ApplicationEntry.ell_compatible_no_transport_chain frame.data third outerHeader tail wire width
      ci payload control nested))
  rintro _ ⟨block, accepted, rfl⟩
  exact compatible_nested_ell _ frame third outerHeader payload block rfl accepted

#print axioms wired_compatible_nested_ell_accepted
#print axioms wireless_compatible_nested_ell_accepted

private theorem strict_empty_ended_ell (input : Slice U8) (chain : ApplicationEntry.CompleteEllChain input.val) :
    decodeStrictApplication input ⦃ result => result = .Err .MissingControlInformation ⦄ := by
  rw [decodeStrictApplication, ApplicationEntry.ell_strict_complete_chain input chain]
  exact (spec_ok _).2 rfl

theorem wired_strict_empty_ended_ell (data input : Slice U8) (frame : WiredFrame)
    (admitted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some input)
    (chain : ApplicationEntry.CompleteEllChain input.val) :
    parseStrictWired data ⦃ outcome => outcome = .Err (.ApplicationLayerError .MissingControlInformation) ⦄ :=
  wired_strict_application_error data input frame _ admitted hasPayload (strict_empty_ended_ell input chain)

theorem wireless_strict_empty_ended_ell (data : Slice U8) (frame : wireless_mbus_link_layer.WirelessFrame)
    (admitted : WirelessLink.agrees data.val (.Ok frame))
    (chain : ApplicationEntry.CompleteEllChain frame.data.val) :
    parseStrictWireless data ⦃ outcome => outcome = .Err (.ApplicationLayerError .MissingControlInformation) ⦄ :=
  wireless_strict_admitted_application_error data frame _ admitted (strict_empty_ended_ell frame.data chain)

private theorem compatible_empty_ended_ell (input : Slice U8) (chain : ApplicationEntry.CompleteEllChain input.val) :
    decodeApplication input ⦃ result => result = .Err .MissingControlInformation ⦄ := by
  change ApplicationEntry.parse input ⦃ result => result = .Err .MissingControlInformation ⦄
  rw [ApplicationEntry.ell_compatible_complete_chain input chain]
  exact (spec_ok _).2 rfl

theorem wired_compatible_empty_ended_ell (data input : Slice U8) (frame : WiredFrame)
    (admitted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some input)
    (chain : ApplicationEntry.CompleteEllChain input.val) :
    parseWired data ⦃ result => result = .Ok ⟨frame, none, none, some .MissingControlInformation⟩ ⦄ :=
  wired_application_error data input frame _ admitted hasPayload (compatible_empty_ended_ell input chain)

theorem wireless_compatible_empty_ended_ell (data : Slice U8) (frame : wireless_mbus_link_layer.WirelessFrame)
    (admitted : WirelessLink.agrees data.val (.Ok frame))
    (chain : ApplicationEntry.CompleteEllChain frame.data.val) :
    parseWireless data ⦃ result => result = .Ok ⟨frame, none, none, some .MissingControlInformation⟩ ⦄ := by
  apply spec_mono (wireless_compatible_admitted_payload data frame _ admitted
    (compatible_empty_ended_ell frame.data chain))
  rintro _ ⟨_, rfl, rfl⟩
  rfl

#print axioms wired_compatible_empty_ended_ell
#print axioms wireless_compatible_empty_ended_ell

#print axioms wired_strict_nested_ell_accepted
#print axioms wireless_strict_nested_ell_accepted
#print axioms wired_strict_empty_ended_ell
#print axioms wireless_strict_empty_ended_ell

def ellFormatTwoFrameAgrees (frame : F) (tail : List U8) (strict : Bool)
    (result : core.result.Result (MbusData F) MbusError) : Prop :=
  match ExtendedLinkProof.expected .FormatII tail with
  | .Err error =>
    result = if strict then .Err (.ApplicationLayerError error) else .Ok ⟨frame, none, none, some error⟩
  | .Ok (ell, _) =>
    ∃ (header : ShortTplHeader) (payload : Slice U8),
      header.control_information = 0x8D#u8 ∧ header.access_number = ell.access_number ∧
      header.status = ell.communication_control ∧ header.configuration_field.raw.val = 0 ∧
      payload.val = tail.drop 8 ∧ result =
        .Ok ⟨frame, some (.VariableDataStructureWithShortTplHeader (some ell) none header payload),
          some ⟨0#usize, payload, none⟩, none⟩

private theorem assemble_ell_format_two (frame : F) (tail : List U8) (strict : Bool)
    (block : ApplicationResult) (decoded : EllFormatTwoEntry.agrees tail block) :
    ellFormatTwoFrameAgrees frame tail strict
      (if strict then assembleStrict frame block else .Ok (assemble frame (some block))) := by
  cases ready : ExtendedLinkProof.expected .FormatII tail with
  | Err error =>
    simp only [EllFormatTwoEntry.agrees, ready] at decoded
    subst block
    rw [ellFormatTwoFrameAgrees, ready]
    cases strict <;> rfl
  | Ok pair =>
    obtain ⟨ell, consumed⟩ := pair
    simp only [EllFormatTwoEntry.agrees, ready] at decoded
    obtain ⟨header, payload, ci, access, status, config, suffix, rfl⟩ := decoded
    rw [ellFormatTwoFrameAgrees, ready]
    cases strict <;> exact ⟨header, payload, ci, access, status, config, suffix, rfl⟩

theorem wired_strict_ell_format_two (data payload : Slice U8) (frame : WiredFrame) (tail : List U8)
    (accepted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some payload) (wire : payload.val = 0x8D#u8 :: tail) :
    parseStrictWired data ⦃ ellFormatTwoFrameAgrees frame tail true ⦄ := by
  apply spec_mono (wired_strict_payload data payload frame _ accepted hasPayload
    (EllFormatTwoEntry.strict payload tail wire))
  rintro _ ⟨block, decoded, rfl⟩
  exact assemble_ell_format_two frame tail true block decoded

theorem wireless_strict_ell_format_two (data : Slice U8) (frame : wireless_mbus_link_layer.WirelessFrame)
    (tail : List U8) (accepted : WirelessLink.agrees data.val (.Ok frame))
    (wire : frame.data.val = 0x8D#u8 :: tail) :
    parseStrictWireless data ⦃ ellFormatTwoFrameAgrees frame tail true ⦄ := by
  apply spec_mono (wireless_strict_admitted_payload data frame _ accepted
    (EllFormatTwoEntry.strict frame.data tail wire))
  rintro _ ⟨block, decoded, rfl⟩
  exact assemble_ell_format_two frame tail true block decoded

theorem wired_compatible_ell_format_two (data payload : Slice U8) (frame : WiredFrame) (tail : List U8)
    (accepted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some payload) (wire : payload.val = 0x8D#u8 :: tail) :
    parseWired data ⦃ ellFormatTwoFrameAgrees frame tail false ⦄ := by
  apply spec_mono (wired_compatible_payload data payload frame _ accepted hasPayload
    (EllFormatTwoEntry.compatible payload tail wire))
  rintro _ ⟨block, decoded, rfl⟩
  exact assemble_ell_format_two frame tail false block decoded

theorem wireless_compatible_ell_format_two (data : Slice U8)
    (frame : wireless_mbus_link_layer.WirelessFrame) (tail : List U8)
    (accepted : WirelessLink.agrees data.val (.Ok frame))
    (wire : frame.data.val = 0x8D#u8 :: tail) :
    parseWireless data ⦃ ellFormatTwoFrameAgrees frame tail false ⦄ := by
  apply spec_mono (wireless_compatible_admitted_payload data frame _ accepted
    (EllFormatTwoEntry.compatible frame.data tail wire))
  rintro _ ⟨block, decoded, rfl⟩
  exact assemble_ell_format_two frame tail false block decoded

#print axioms wired_strict_ell_format_two
#print axioms wireless_strict_ell_format_two
#print axioms wired_compatible_ell_format_two
#print axioms wireless_compatible_ell_format_two

def fixedDataFrameAgrees (frame : F) (tail : List U8) (strict : Bool)
    (result : core.result.Result (MbusData F) MbusError) : Prop :=
  match FixedDataEntry.expected tail with
  | .error .short =>
    result = if strict then .Err (.ApplicationLayerError .InsufficientData)
      else .Ok ⟨frame, none, none, some .InsufficientData⟩
  | .error (.invalid digits expected) =>
    ∃ partialNumber : U32, partialNumber.val = expected ∧
      let error := m_bus_core.ApplicationLayerError.IdentificationNumberError digits partialNumber
      result = if strict then .Err (.ApplicationLayerError error) else .Ok ⟨frame, none, none, some error⟩
  | .ok expected =>
    ∃ block, FixedDataEntry.agrees (.ok expected) (.Ok block) ∧
      result = .Ok ⟨frame, some block, none, none⟩

private theorem assemble_fixed_data (frame : F) (tail : List U8) (strict : Bool)
    (block : ApplicationResult) (decoded : FixedDataEntry.agrees (FixedDataEntry.expected tail) block) :
    fixedDataFrameAgrees frame tail strict
      (if strict then assembleStrict frame block else .Ok (assemble frame (some block))) := by
  cases read : FixedDataEntry.expected tail with
  | error error =>
    cases error with
    | short =>
      simp only [read, FixedDataEntry.agrees] at decoded
      subst block
      rw [fixedDataFrameAgrees, read]
      cases strict <;> rfl
    | invalid digits expected =>
      cases block with
      | Ok block => simp only [read, FixedDataEntry.agrees] at decoded
      | Err error =>
        cases error <;> simp only [read, FixedDataEntry.agrees] at decoded
        next original partialNumber =>
          obtain ⟨rfl, value⟩ := decoded
          rw [fixedDataFrameAgrees, read]
          cases strict <;> exact ⟨partialNumber, value, rfl⟩
  | ok expected =>
    rw [fixedDataFrameAgrees, read]
    cases block with
    | Err error => simp only [read, FixedDataEntry.agrees] at decoded
    | Ok block =>
      have exactBlock : FixedDataEntry.agrees (.ok expected) (.Ok block) := by simpa only [read] using decoded
      cases block <;> simp only [FixedDataEntry.agrees] at exactBlock
      next identification access status deviceAndUnit first second =>
        cases strict <;> exact
          ⟨.FixedDataStructure identification access status deviceAndUnit first second, exactBlock, rfl⟩

theorem wired_strict_fixed_data (model : FixedDataEntry.IteratorContract)
    (data payload : Slice U8) (frame : WiredFrame) (ci : U8) (tail : List U8)
    (accepted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some payload) (legacy : ci = 0x73#u8 ∨ ci = 0x77#u8)
    (wire : payload.val = ci :: tail) :
    parseStrictWired data ⦃ fixedDataFrameAgrees frame tail true ⦄ := by
  apply spec_mono (wired_strict_payload data payload frame _ accepted hasPayload
    (FixedDataEntry.complete model payload true ci tail legacy wire))
  rintro _ ⟨block, decoded, rfl⟩
  exact assemble_fixed_data frame tail true block decoded

theorem wireless_strict_fixed_data (model : FixedDataEntry.IteratorContract)
    (data : Slice U8) (frame : wireless_mbus_link_layer.WirelessFrame) (ci : U8) (tail : List U8)
    (accepted : WirelessLink.agrees data.val (.Ok frame))
    (legacy : ci = 0x73#u8 ∨ ci = 0x77#u8) (wire : frame.data.val = ci :: tail) :
    parseStrictWireless data ⦃ fixedDataFrameAgrees frame tail true ⦄ := by
  apply spec_mono (wireless_strict_admitted_payload data frame _ accepted
    (FixedDataEntry.complete model frame.data true ci tail legacy wire))
  rintro _ ⟨block, decoded, rfl⟩
  exact assemble_fixed_data frame tail true block decoded

theorem wired_compatible_fixed_data (model : FixedDataEntry.IteratorContract)
    (data payload : Slice U8) (frame : WiredFrame) (ci : U8) (tail : List U8)
    (accepted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some payload) (legacy : ci = 0x73#u8 ∨ ci = 0x77#u8)
    (wire : payload.val = ci :: tail) :
    parseWired data ⦃ fixedDataFrameAgrees frame tail false ⦄ := by
  apply spec_mono (wired_compatible_payload data payload frame _ accepted hasPayload
    (FixedDataEntry.complete model payload false ci tail legacy wire))
  rintro _ ⟨block, decoded, rfl⟩
  exact assemble_fixed_data frame tail false block decoded

theorem wireless_compatible_fixed_data (model : FixedDataEntry.IteratorContract)
    (data : Slice U8) (frame : wireless_mbus_link_layer.WirelessFrame) (ci : U8) (tail : List U8)
    (accepted : WirelessLink.agrees data.val (.Ok frame))
    (legacy : ci = 0x73#u8 ∨ ci = 0x77#u8) (wire : frame.data.val = ci :: tail) :
    parseWireless data ⦃ fixedDataFrameAgrees frame tail false ⦄ := by
  apply spec_mono (wireless_compatible_admitted_payload data frame _ accepted
    (FixedDataEntry.complete model frame.data false ci tail legacy wire))
  rintro _ ⟨block, decoded, rfl⟩
  exact assemble_fixed_data frame tail false block decoded

#print axioms wired_strict_fixed_data
#print axioms wireless_strict_fixed_data
#print axioms wired_compatible_fixed_data
#print axioms wireless_compatible_fixed_data

def shortTransportFrameAgrees (admitted : F → Prop) (ci : U8) (transport : List U8)
    (truncated : core.result.Result (MbusData F) MbusError → Prop) :
    core.result.Result (MbusData F) MbusError → Prop :=
  match transport with
  | _ :: _ :: _ :: _ :: bytes => fun outcome =>
    ∃ (frame : F) (header : ShortTplHeader) (payload : Slice U8),
      admitted frame ∧ OmsShortTransport.agrees ci transport (.Ok header) ∧ payload.val = bytes ∧
      outcome = .Ok ⟨frame, some (.VariableDataStructureWithShortTplHeader none none header payload),
        some ⟨0#usize, payload, none⟩, none⟩
  | _ => truncated

private theorem assemble_short_transport (admitted : F → Prop) (frame : F) (ci : U8)
    (transport : List U8) (block : ApplicationResult) (valid : admitted frame)
    (decoded : ShortTransportEntryProof.agrees ci transport block) :
    shortTransportFrameAgrees admitted ci transport (· = .Err (.ApplicationLayerError .InsufficientData))
      (assembleStrict frame block) := by
  rcases transport with _ | ⟨a, _ | ⟨b, _ | ⟨l, _ | ⟨h, tail⟩⟩⟩⟩
  all_goals simp only [ShortTransportEntryProof.agrees] at decoded
  all_goals try (subst block; rfl)
  obtain ⟨header, payload, fields, bytes, rfl⟩ := decoded
  exact ⟨frame, header, payload, valid, fields, bytes, rfl⟩

theorem wired_strict_short_transport_correct (data payload : Slice U8) (frame : WiredFrame)
    (ci : U8) (tail : List U8)
    (accepted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some payload)
    (wire : payload.val = ci :: tail) (valid : ShortTransportEntryProof.supported ci) :
    parseStrictWired data
      ⦃ shortTransportFrameAgrees (· = frame) ci (if ci = 0xA0#u8 then tail.drop 1 else tail)
        (· = .Err (.ApplicationLayerError .InsufficientData)) ⦄ := by
  apply spec_mono (wired_strict_payload data payload frame _ accepted hasPayload
    (ShortTransportEntryProof.strict_short_transport_correct payload ci tail wire valid))
  rintro _ ⟨block, decoded, rfl⟩
  exact assemble_short_transport (· = frame) frame ci _ block rfl decoded

theorem wireless_strict_short_transport_correct (data : Slice U8)
    (frame : wireless_mbus_link_layer.WirelessFrame) (ci : U8) (tail : List U8)
    (accepted : WirelessLink.agrees data.val (.Ok frame))
    (wire : frame.data.val = ci :: tail) (valid : ShortTransportEntryProof.supported ci) :
    parseStrictWireless data
      ⦃ shortTransportFrameAgrees (· = frame)
        ci (if ci = 0xA0#u8 then tail.drop 1 else tail)
        (· = .Err (.ApplicationLayerError .InsufficientData)) ⦄ := by
  apply spec_mono (wireless_strict_admitted_payload data frame _ accepted
    (ShortTransportEntryProof.strict_short_transport_correct frame.data ci tail wire valid))
  rintro _ ⟨block, decoded, rfl⟩
  exact assemble_short_transport _ frame ci _ block rfl decoded

def compatibleTruncation (admitted : F → Prop) (outcome : core.result.Result (MbusData F) MbusError) : Prop :=
  ∃ frame, admitted frame ∧ outcome = .Ok ⟨frame, none, none, some .InsufficientData⟩

private theorem assemble_compatible_short_transport (admitted : F → Prop) (frame : F) (ci : U8)
    (transport : List U8) (block : ApplicationResult) (valid : admitted frame)
    (decoded : ShortTransportEntryProof.agrees ci transport block) :
    shortTransportFrameAgrees admitted ci transport (compatibleTruncation admitted)
      (.Ok (assemble frame (some block))) := by
  rcases transport with _ | ⟨a, _ | ⟨b, _ | ⟨l, _ | ⟨h, tail⟩⟩⟩⟩
  all_goals simp only [ShortTransportEntryProof.agrees] at decoded
  all_goals try (subst block; exact ⟨frame, valid, rfl⟩)
  obtain ⟨header, payload, fields, bytes, rfl⟩ := decoded
  exact ⟨frame, header, payload, valid, fields, bytes, rfl⟩

theorem wired_compatible_short_transport_correct (data payload : Slice U8) (frame : WiredFrame)
    (ci : U8) (tail : List U8)
    (accepted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some payload)
    (wire : payload.val = ci :: tail) (valid : ShortTransportEntryProof.supported ci) :
    parseWired data
      ⦃ shortTransportFrameAgrees (· = frame) ci (if ci = 0xA0#u8 then tail.drop 1 else tail)
        (compatibleTruncation (· = frame)) ⦄ := by
  apply spec_mono (wired_compatible_payload data payload frame _ accepted hasPayload
    (ShortTransportEntryProof.compatible_short_transport_correct payload ci tail wire valid))
  rintro _ ⟨block, decoded, rfl⟩
  exact assemble_compatible_short_transport (· = frame) frame ci _ block rfl decoded

theorem wireless_compatible_short_transport_correct (data : Slice U8)
    (frame : wireless_mbus_link_layer.WirelessFrame) (ci : U8) (tail : List U8)
    (accepted : WirelessLink.agrees data.val (.Ok frame))
    (wire : frame.data.val = ci :: tail) (valid : ShortTransportEntryProof.supported ci) :
    parseWireless data
      ⦃ shortTransportFrameAgrees (· = frame)
        ci (if ci = 0xA0#u8 then tail.drop 1 else tail)
        (compatibleTruncation (· = frame)) ⦄ := by
  apply spec_mono (wireless_compatible_admitted_payload data frame _ accepted
    (ShortTransportEntryProof.compatible_short_transport_correct frame.data ci tail wire valid))
  rintro _ ⟨block, decoded, rfl⟩
  exact assemble_compatible_short_transport _ frame ci _ block rfl decoded

#print axioms wired_compatible_short_transport_correct
#print axioms wireless_compatible_short_transport_correct

private theorem strict_long_error (input : Slice U8) (ci : OmsLongTransport.LegacyControl)
    (tail : List U8) (wire : input.val = ci.byte :: tail) (error : m_bus_core.ApplicationLayerError)
    (rejected : parse_long_user_data ci.controlInformation ci.byte input = ok (.Err error)) :
    decodeStrictApplication input ⦃ outcome => outcome = .Err error ⦄ := by
  rw [decodeStrictApplication, parse_application_layer_strict_afl,
    OmsLongTransport.long_dispatch input ci tail true wire, rejected]
  exact (spec_ok _).2 rfl

private theorem strict_long_truncated (input : Slice U8) (ci : OmsLongTransport.LegacyControl)
    (tail : List U8) (wire : input.val = ci.byte :: tail) (short : input.val.length < 5) :
    decodeStrictApplication input ⦃ outcome => outcome = .Err .InsufficientData ⦄ :=
  strict_long_error input ci tail wire _ (OmsLongTransport.identification_truncated input ci ci.byte short)

private theorem strict_long_truncated_after_identification (input : Slice U8)
    (ci : OmsLongTransport.LegacyControl) (id0 id1 id2 id3 : U8) (tail : List U8) (number : Nat)
    (wire : input.val = ci.byte :: id0 :: id1 :: id2 :: id3 :: tail) (short : tail.length < 8)
    (valid : MeterIdentification.decimalValue 0
      (OmsLongTransport.identificationBytes ci id0 id1 id2 id3).val.reverse = .ok number) :
    decodeStrictApplication input ⦃ outcome => outcome = .Err .InsufficientData ⦄ :=
  strict_long_error input ci _ wire _ (OmsLongTransport.truncated_after_valid_identification
    input ci ci.byte ci.byte id0 id1 id2 id3 tail number wire short valid)

private theorem strict_long_invalid_identification (input : Slice U8)
    (ci : OmsLongTransport.LegacyControl) (id0 id1 id2 id3 : U8) (tail : List U8) (partialValue : Nat)
    (wire : input.val = ci.byte :: id0 :: id1 :: id2 :: id3 :: tail)
    (invalid : MeterIdentification.decimalValue 0
      (OmsLongTransport.identificationBytes ci id0 id1 id2 id3).val.reverse = .error partialValue) :
    ∃ accumulator : U32, accumulator.val = partialValue ∧
      (decodeStrictApplication input ⦃ outcome => outcome = .Err (.IdentificationNumberError
        (OmsLongTransport.identificationBytes ci id0 id1 id2 id3) accumulator) ⦄) := by
  obtain ⟨accumulator, value, rejected⟩ := OmsLongTransport.invalid_identification
    input ci ci.byte ci.byte id0 id1 id2 id3 tail partialValue wire invalid
  exact ⟨accumulator, value, strict_long_error input ci _ wire _ rejected⟩

theorem wired_strict_long_truncated (data payload : Slice U8) (frame : WiredFrame)
    (ci : OmsLongTransport.LegacyControl) (tail : List U8)
    (accepted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some payload)
    (wire : payload.val = ci.byte :: tail) (short : payload.val.length < 5) :
    parseStrictWired data ⦃ outcome => outcome = .Err (.ApplicationLayerError .InsufficientData) ⦄ :=
  wired_strict_application_error data payload frame _ accepted hasPayload
    (strict_long_truncated payload ci tail wire short)

theorem wireless_strict_long_truncated (data : Slice U8) (frame : wireless_mbus_link_layer.WirelessFrame)
    (ci : OmsLongTransport.LegacyControl) (tail : List U8)
    (accepted : WirelessLink.agrees data.val (.Ok frame))
    (wire : frame.data.val = ci.byte :: tail) (short : frame.data.val.length < 5) :
    parseStrictWireless data ⦃ outcome => outcome = .Err (.ApplicationLayerError .InsufficientData) ⦄ :=
  wireless_strict_admitted_application_error data frame _ accepted
    (strict_long_truncated frame.data ci tail wire short)

theorem wired_strict_long_truncated_after_identification (data payload : Slice U8) (frame : WiredFrame)
    (ci : OmsLongTransport.LegacyControl) (id0 id1 id2 id3 : U8) (tail : List U8) (number : Nat)
    (accepted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some payload)
    (wire : payload.val = ci.byte :: id0 :: id1 :: id2 :: id3 :: tail) (short : tail.length < 8)
    (valid : MeterIdentification.decimalValue 0
      (OmsLongTransport.identificationBytes ci id0 id1 id2 id3).val.reverse = .ok number) :
    parseStrictWired data ⦃ outcome => outcome = .Err (.ApplicationLayerError .InsufficientData) ⦄ :=
  wired_strict_application_error data payload frame _ accepted hasPayload
    (strict_long_truncated_after_identification payload ci id0 id1 id2 id3 tail number wire short valid)

theorem wireless_strict_long_truncated_after_identification (data : Slice U8)
    (frame : wireless_mbus_link_layer.WirelessFrame)
    (ci : OmsLongTransport.LegacyControl) (id0 id1 id2 id3 : U8) (tail : List U8) (number : Nat)
    (accepted : WirelessLink.agrees data.val (.Ok frame))
    (wire : frame.data.val = ci.byte :: id0 :: id1 :: id2 :: id3 :: tail) (short : tail.length < 8)
    (valid : MeterIdentification.decimalValue 0
      (OmsLongTransport.identificationBytes ci id0 id1 id2 id3).val.reverse = .ok number) :
    parseStrictWireless data ⦃ outcome => outcome = .Err (.ApplicationLayerError .InsufficientData) ⦄ :=
  wireless_strict_admitted_application_error data frame _ accepted
    (strict_long_truncated_after_identification frame.data ci id0 id1 id2 id3 tail number wire short valid)

theorem wired_strict_long_invalid_identification (data payload : Slice U8) (frame : WiredFrame)
    (ci : OmsLongTransport.LegacyControl) (id0 id1 id2 id3 : U8) (tail : List U8) (partialValue : Nat)
    (accepted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some payload)
    (wire : payload.val = ci.byte :: id0 :: id1 :: id2 :: id3 :: tail)
    (invalid : MeterIdentification.decimalValue 0
      (OmsLongTransport.identificationBytes ci id0 id1 id2 id3).val.reverse = .error partialValue) :
    ∃ accumulator : U32, accumulator.val = partialValue ∧
      (parseStrictWired data ⦃ outcome => outcome = .Err (.ApplicationLayerError
        (.IdentificationNumberError (OmsLongTransport.identificationBytes ci id0 id1 id2 id3) accumulator)) ⦄) := by
  obtain ⟨accumulator, value, failed⟩ :=
    strict_long_invalid_identification payload ci id0 id1 id2 id3 tail partialValue wire invalid
  exact ⟨accumulator, value, wired_strict_application_error data payload frame _ accepted hasPayload failed⟩

theorem wireless_strict_long_invalid_identification (data : Slice U8)
    (frame : wireless_mbus_link_layer.WirelessFrame)
    (ci : OmsLongTransport.LegacyControl) (id0 id1 id2 id3 : U8) (tail : List U8) (partialValue : Nat)
    (accepted : WirelessLink.agrees data.val (.Ok frame))
    (wire : frame.data.val = ci.byte :: id0 :: id1 :: id2 :: id3 :: tail)
    (invalid : MeterIdentification.decimalValue 0
      (OmsLongTransport.identificationBytes ci id0 id1 id2 id3).val.reverse = .error partialValue) :
    ∃ accumulator : U32, accumulator.val = partialValue ∧
      (parseStrictWireless data ⦃ outcome => outcome = .Err (.ApplicationLayerError
        (.IdentificationNumberError (OmsLongTransport.identificationBytes ci id0 id1 id2 id3) accumulator)) ⦄) := by
  obtain ⟨accumulator, value, failed⟩ :=
    strict_long_invalid_identification frame.data ci id0 id1 id2 id3 tail partialValue wire invalid
  exact ⟨accumulator, value, wireless_strict_admitted_application_error data frame _ accepted failed⟩

def longTransportHeaderAgrees (ci : OmsLongTransport.LegacyControl)
    (m0 m1 version device access status low high : U8) (number : Nat) (header : LongTplHeader) : Prop :=
  header.identification_number.number.val = number ∧
  PackedManufacturer.hasCode (core.num.U16.from_le_bytes (Array.make 2#usize [m0, m1]))
    header.manufacturer ∧
  header.version = version ∧
  m_bus_core.DeviceType.Insts.CoreConvertFromU8.from device = ok header.device_type ∧
  header.short_tpl_header.control_information = ci.byte ∧ header.short_tpl_header.access_number = access ∧
  header.short_tpl_header.status = status ∧
  header.short_tpl_header.configuration_field.raw.val = low.val + 256 * high.val ∧
  header.lsb_order = ci.order

def longTransportFrameAgrees (admitted : F → Prop) (headerAgrees : LongTplHeader → Prop)
    (bytes : List U8) (outcome : core.result.Result (MbusData F) MbusError) : Prop :=
  ∃ (frame : F) (header : LongTplHeader) (payload : Slice U8),
    admitted frame ∧ headerAgrees header ∧ payload.val = bytes ∧
    outcome = .Ok ⟨frame, some (.VariableDataStructureWithLongTplHeader none none header payload),
      some ⟨0#usize, payload, none⟩, none⟩

private theorem strict_long_application_accepted (input : Slice U8)
    (ci : OmsLongTransport.LegacyControl)
    (id0 id1 id2 id3 m0 m1 version device access status low high : U8) (payload : List U8) (number : Nat)
    (wire : input.val =
      ci.byte :: id0 :: id1 :: id2 :: id3 :: m0 :: m1 :: version :: device :: access :: status ::
        low :: high :: payload)
    (valid : MeterIdentification.decimalValue 0
      (OmsLongTransport.identificationBytes ci id0 id1 id2 id3).val.reverse = .ok number) :
    decodeStrictApplication input ⦃ outcome =>
      ∃ (header : LongTplHeader) (bytes : Slice U8),
        longTransportHeaderAgrees ci m0 m1 version device access status low high number header ∧
        bytes.val = payload ∧ outcome = .Ok (.VariableDataStructureWithLongTplHeader none none header bytes) ⦄ := by
  obtain ⟨header, parsed, fields⟩ := OmsLongTransport.complete_header_accepted input ci true
    id0 id1 id2 id3 m0 m1 version device access status low high payload number wire valid
  rw [decodeStrictApplication, parse_application_layer_strict_afl, parsed]
  exact (spec_ok _).2 ⟨header, input.drop 13#usize, fields, by simp [wire], rfl⟩

theorem wired_strict_long_accepted (data input : Slice U8) (frame : WiredFrame)
    (ci : OmsLongTransport.LegacyControl)
    (id0 id1 id2 id3 m0 m1 version device access status low high : U8) (payload : List U8) (number : Nat)
    (accepted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some input)
    (wire : input.val =
      ci.byte :: id0 :: id1 :: id2 :: id3 :: m0 :: m1 :: version :: device :: access :: status ::
        low :: high :: payload)
    (valid : MeterIdentification.decimalValue 0
      (OmsLongTransport.identificationBytes ci id0 id1 id2 id3).val.reverse = .ok number) :
    parseStrictWired data ⦃ longTransportFrameAgrees (· = frame)
      (longTransportHeaderAgrees ci m0 m1 version device access status low high number) payload ⦄ := by
  apply spec_mono (wired_strict_payload data input frame _ accepted hasPayload
    (strict_long_application_accepted input ci id0 id1 id2 id3 m0 m1 version device access status low high
      payload number wire valid))
  rintro _ ⟨_, ⟨header, bytes, fields, payloadEq, rfl⟩, rfl⟩
  exact ⟨frame, header, bytes, rfl, fields, payloadEq, rfl⟩

theorem wireless_strict_long_accepted (data : Slice U8) (frame : wireless_mbus_link_layer.WirelessFrame)
    (ci : OmsLongTransport.LegacyControl)
    (id0 id1 id2 id3 m0 m1 version device access status low high : U8) (payload : List U8) (number : Nat)
    (accepted : WirelessLink.agrees data.val (.Ok frame))
    (wire : frame.data.val =
      ci.byte :: id0 :: id1 :: id2 :: id3 :: m0 :: m1 :: version :: device :: access :: status ::
        low :: high :: payload)
    (valid : MeterIdentification.decimalValue 0
      (OmsLongTransport.identificationBytes ci id0 id1 id2 id3).val.reverse = .ok number) :
    parseStrictWireless data ⦃ longTransportFrameAgrees (· = frame)
      (longTransportHeaderAgrees ci m0 m1 version device access status low high number) payload ⦄ := by
  apply spec_mono (wireless_strict_admitted_payload data frame _ accepted
    (strict_long_application_accepted frame.data ci id0 id1 id2 id3 m0 m1 version device access status low high
      payload number wire valid))
  rintro _ ⟨_, ⟨header, bytes, fields, payloadEq, rfl⟩, rfl⟩
  exact ⟨frame, header, bytes, rfl, fields, payloadEq, rfl⟩

def longApplicationAgrees (ci : OmsLongTransport.LegacyControl) (tail : List U8)
    (outcome : ApplicationResult) : Prop :=
  match tail with
  | id0 :: id1 :: id2 :: id3 :: rest =>
    let id := OmsLongTransport.identificationBytes ci id0 id1 id2 id3
    match MeterIdentification.decimalValue 0 id.val.reverse with
    | .error partialValue => ∃ accumulator : U32, accumulator.val = partialValue ∧
        outcome = .Err (.IdentificationNumberError id accumulator)
    | .ok number =>
      match rest with
      | m0 :: m1 :: version :: device :: access :: status :: low :: high :: payload =>
        ∃ (header : LongTplHeader) (bytes : Slice U8),
          longTransportHeaderAgrees ci m0 m1 version device access status low high number header ∧
          bytes.val = payload ∧ outcome = .Ok (.VariableDataStructureWithLongTplHeader none none header bytes)
      | _ => outcome = .Err .InsufficientData
  | _ => outcome = .Err .InsufficientData

private theorem strict_long_application_correct (input : Slice U8) (ci : OmsLongTransport.LegacyControl)
    (tail : List U8) (wire : input.val = ci.byte :: tail) :
    decodeStrictApplication input ⦃ longApplicationAgrees ci tail ⦄ := by
  rcases tail with _ | ⟨id0, _ | ⟨id1, _ | ⟨id2, _ | ⟨id3, rest⟩⟩⟩⟩
  all_goals try exact strict_long_truncated input ci _ wire (by simp [wire])
  cases decimal : MeterIdentification.decimalValue 0
      (OmsLongTransport.identificationBytes ci id0 id1 id2 id3).val.reverse with
  | error partialValue =>
    obtain ⟨accumulator, value, rejected⟩ :=
      strict_long_invalid_identification input ci id0 id1 id2 id3 rest partialValue wire decimal
    apply spec_mono rejected
    intro result same
    simp only [longApplicationAgrees, decimal]
    exact ⟨accumulator, value, same⟩
  | ok number =>
    change decodeStrictApplication input ⦃ result => longApplicationAgrees ci _ result ⦄
    simp only [longApplicationAgrees, decimal]
    rcases rest with _ | ⟨m0, _ | ⟨m1, _ | ⟨version, _ | ⟨device, _ | ⟨access, _ | ⟨status, _ | ⟨low, _ | ⟨high, payload⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals first
      | exact strict_long_truncated_after_identification input ci id0 id1 id2 id3 _ number wire (by simp) decimal
      | exact strict_long_application_accepted input ci id0 id1 id2 id3 m0 m1 version device access status low high
          payload number wire decimal

private theorem compatible_long_application_correct (input : Slice U8) (ci : OmsLongTransport.LegacyControl)
    (tail : List U8) (wire : input.val = ci.byte :: tail) :
    decodeApplication input ⦃ longApplicationAgrees ci tail ⦄ := by
  have checked := strict_long_application_correct input ci tail wire
  change UserDataBlock.parse input true ⦃ _ ⦄ at checked
  change UserDataBlock.parse input false ⦃ _ ⦄
  rw [OmsLongTransport.long_dispatch input ci tail true wire] at checked
  rw [OmsLongTransport.long_dispatch input ci tail false wire]
  exact checked

theorem wired_long_transport_correct (data input : Slice U8) (frame : WiredFrame)
    (ci : OmsLongTransport.LegacyControl) (tail : List U8)
    (admitted : (WiredFrames.predict data.val).agrees (.Ok frame)) (hasPayload : wiredPayload frame = some input)
    (wire : input.val = ci.byte :: tail) :
    (parseWired data ⦃ result => ∃ block, longApplicationAgrees ci tail block ∧
      result = .Ok (assemble frame (some block)) ⦄) ∧
    (parseStrictWired data ⦃ result => ∃ block, longApplicationAgrees ci tail block ∧
      result = assembleStrict frame block ⦄) :=
  ⟨wired_compatible_payload data input frame _ admitted hasPayload (compatible_long_application_correct input ci tail wire),
   wired_strict_payload data input frame _ admitted hasPayload (strict_long_application_correct input ci tail wire)⟩

theorem wireless_long_transport_correct (data : Slice U8) (frame : wireless_mbus_link_layer.WirelessFrame)
    (ci : OmsLongTransport.LegacyControl) (tail : List U8)
    (admitted : WirelessLink.agrees data.val (.Ok frame)) (wire : frame.data.val = ci.byte :: tail) :
    (parseWireless data ⦃ result => ∃ block, longApplicationAgrees ci tail block ∧
      result = .Ok (assemble frame (some block)) ⦄) ∧
    (parseStrictWireless data ⦃ result => ∃ block, longApplicationAgrees ci tail block ∧
      result = assembleStrict frame block ⦄) :=
  ⟨wireless_compatible_admitted_payload data frame _ admitted (compatible_long_application_correct frame.data ci tail wire),
   wireless_strict_admitted_payload data frame _ admitted (strict_long_application_correct frame.data ci tail wire)⟩

#print axioms wired_long_transport_correct
#print axioms wireless_long_transport_correct

theorem wireless_strict_rejects_afl_message_length (data : Slice U8)
    (frame : wireless_mbus_link_layer.WirelessFrame)
    (accepted : WirelessLink.agrees data.val (.Ok frame))
    (forbidden : hasForbiddenAflLength frame.data.val) :
    parseStrictWireless data ⦃ outcome => outcome = .Err (.ApplicationLayerError aflLengthError) ⦄ :=
  wireless_strict_admitted_application_error data frame aflLengthError accepted
    (strict_afl_length_error frame.data forbidden)

private theorem strict_afl_length_flag_error (payload : Slice U8) (size low high control : U8)
    (tail : List U8) (wire : payload.val = 0x90#u8 :: size :: low :: high :: control :: tail)
    (flag : high.bv.getLsbD 4 = true ∨ control.bv.getLsbD 6 = true) :
    ∃ error, AflHeaderProof.requireNoMessageLength AflHeaderProof.HeaderFields.messageLength
      (AflHeaderProof.expected payload.val) = .Err error ∧
      (decodeStrictApplication payload ⦃ outcome => outcome = .Err error ⦄) := by
  obtain ⟨error, decoded, rejected⟩ :=
    ApplicationEntry.strict_afl_rejects_length_flag payload size low high control tail wire flag
  refine ⟨error, decoded, ?_⟩
  rw [decodeStrictApplication, rejected]
  exact (spec_ok _).2 rfl

theorem wired_strict_rejects_afl_length_flag (data payload : Slice U8) (frame : WiredFrame)
    (size low high control : U8) (tail : List U8)
    (accepted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some payload)
    (wire : payload.val = 0x90#u8 :: size :: low :: high :: control :: tail)
    (flag : high.bv.getLsbD 4 = true ∨ control.bv.getLsbD 6 = true) :
    ∃ error, AflHeaderProof.requireNoMessageLength AflHeaderProof.HeaderFields.messageLength
      (AflHeaderProof.expected payload.val) = .Err error ∧
      (parseStrictWired data ⦃ outcome => outcome = .Err (.ApplicationLayerError error) ⦄) := by
  obtain ⟨error, decoded, failed⟩ := strict_afl_length_flag_error payload size low high control tail wire flag
  exact ⟨error, decoded, wired_strict_application_error data payload frame error accepted hasPayload failed⟩

theorem wireless_strict_rejects_afl_length_flag (data : Slice U8)
    (frame : wireless_mbus_link_layer.WirelessFrame)
    (size low high control : U8) (tail : List U8)
    (accepted : WirelessLink.agrees data.val (.Ok frame))
    (wire : frame.data.val = 0x90#u8 :: size :: low :: high :: control :: tail)
    (flag : high.bv.getLsbD 4 = true ∨ control.bv.getLsbD 6 = true) :
    ∃ error, AflHeaderProof.requireNoMessageLength AflHeaderProof.HeaderFields.messageLength
      (AflHeaderProof.expected frame.data.val) = .Err error ∧
      (parseStrictWireless data ⦃ outcome => outcome = .Err (.ApplicationLayerError error) ⦄) := by
  obtain ⟨error, decoded, failed⟩ := strict_afl_length_flag_error frame.data size low high control tail wire flag
  exact ⟨error, decoded, wireless_strict_admitted_application_error data frame error accepted failed⟩

private def fixtureSlice (bytes : List U8) (bounded : bytes.length ≤ U32.max) : Slice U8 :=
  .from bytes (bounded.trans (by scalar_tac))

private def mode7LengthPayload : Slice U8 :=
  fixtureSlice AflHeaderProof.mode7LengthFixture (by rw [U32.max_eq]; decide)

private theorem mode7_length_fixture_forbidden :
    hasForbiddenAflLength mode7LengthPayload.val := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  have present := AflHeaderProof.mode7_length_fixture_compatibility
  change ∃ header length, AflHeaderProof.expected AflHeaderProof.mode7LengthFixture = .Ok header ∧
    header.messageLength = some length
  cases decoded : AflHeaderProof.expected AflHeaderProof.mode7LengthFixture with
  | Err error => simp [decoded] at present
  | Ok header => exact ⟨header, 22#u16, rfl, by simpa only [decoded] using present⟩

def wiredMode7LengthFixture : Slice U8 :=
  let content := 0x08#u8 :: 0x03#u8 :: AflHeaderProof.mode7LengthFixture
  let length := U8.ofNatCore content.length (by decide)
  let checksum := U8.ofNatCore (WiredChecksum.byteSum content % 256) (Nat.mod_lt _ (by decide))
  fixtureSlice ([0x68#u8, length, length, 0x68#u8] ++ content ++ [checksum, 0x16#u8]) (by
    rw [U32.max_eq]
    decide)

theorem wired_mode7_length_fixture_rejected :
    parseStrictWired wiredMode7LengthFixture
      ⦃ outcome => outcome = .Err (.ApplicationLayerError aflLengthError) ⦄ := by
  let frame : WiredFrame := .LongFrame (.RspUd false false) (.Primary 0x03#u8) mode7LengthPayload
  apply wired_strict_rejects_afl_message_length _ mode7LengthPayload frame _ rfl mode7_length_fixture_forbidden
  have predicted : WiredFrames.predict wiredMode7LengthFixture.val =
      .payload 0x08#u8 (.RspUd false false) (.Primary 0x03#u8) AflHeaderProof.mode7LengthFixture := by rfl
  rw [predicted]
  exact ⟨by decide, rfl, rfl, rfl⟩

def wirelessMode7LengthFixture : Slice U8 :=
  let bytes := [0x44#u8, 0x93#u8, 0x15#u8, 0x78#u8, 0x56#u8, 0x34#u8, 0x12#u8, 0x33#u8, 0x03#u8] ++
    AflHeaderProof.mode7LengthFixture
  let length := U8.ofNatCore bytes.length (by decide)
  fixtureSlice (length :: bytes) (by rw [U32.max_eq]; decide)

private def wirelessMode7Id : wireless_mbus_link_layer.ManufacturerId where
  manufacturer_code := ⟨Array.make 3#usize ['E', 'L', 'S']⟩
  identification_number := ⟨12345678#u32⟩
  device_type := .GasMeter
  version := 0x33#u8
  is_unique_globally := true

set_option maxRecDepth 10000 in
theorem wireless_mode7_length_fixture_rejected :
    parseStrictWireless wirelessMode7LengthFixture
      ⦃ outcome => outcome = .Err (.ApplicationLayerError aflLengthError) ⦄ := by
  let frame : wireless_mbus_link_layer.WirelessFrame :=
    ⟨0x44#u8, some .SndNr, wirelessMode7Id, mode7LengthPayload⟩
  apply wireless_strict_rejects_afl_message_length _ frame _ mode7_length_fixture_forbidden
  change WirelessAddress.agrees (wirelessMode7LengthFixture.val.drop 2) (.Ok wirelessMode7Id) ∧ _
  constructor
  · constructor
    · decide
    constructor
    · change ∀ letter ∈ ([5, 12, 19] : List Nat), PackedManufacturer.letterField letter
      simp [PackedManufacturer.letterField]
    exact ⟨rfl, rfl, rfl, ⟨3#u8, rfl, rfl⟩, rfl⟩
  · refine ⟨rfl, rfl, rfl, ?_⟩
    have noTrailingCrc : OmsFormatA.blockValid wirelessMode7LengthFixture.val = false := by rfl
    have payloadEnd : OmsFormatA.payloadEnd wirelessMode7LengthFixture.val =
        wirelessMode7LengthFixture.val.length := by
      simp [OmsFormatA.payloadEnd, OmsFormatA.trailingCrcOffset, noTrailingCrc]
    rw [payloadEnd]
    rfl

#print axioms wired_mode7_length_fixture_rejected
#print axioms wireless_mode7_length_fixture_rejected

#print axioms wired_strict_long_accepted
#print axioms wireless_strict_long_accepted
#print axioms wired_strict_long_truncated
#print axioms wireless_strict_long_truncated
#print axioms wired_strict_long_truncated_after_identification
#print axioms wireless_strict_long_truncated_after_identification
#print axioms wired_strict_long_invalid_identification
#print axioms wireless_strict_long_invalid_identification
#print axioms wired_strict_short_transport_correct
#print axioms wireless_strict_short_transport_correct
#print axioms wired_strict_rejects_afl_message_length
#print axioms wireless_strict_rejects_afl_message_length
#print axioms wired_strict_rejects_afl_length_flag
#print axioms wireless_strict_rejects_afl_length_flag

#print axioms wireless_root_correct
#print axioms wireless_strict_root_correct

#print axioms wired_strict_payload
#print axioms wired_strict_application_error
#print axioms wired_strict_link_error
#print axioms wired_strict_acknowledgement
#print axioms wireless_strict_payload
#print axioms wireless_strict_application_error
#print axioms wireless_strict_link_error

#print axioms wired_link_error
#print axioms wired_acknowledgement
#print axioms wired_short_frame
#print axioms wired_application_error
#print axioms wireless_correct
#print axioms wired_correct

theorem wired_strict_requires_ci (data payload : Slice U8) (frame : WiredFrame)
    (admitted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some payload) (empty : payload.val = []) :
    parseStrictWired data ⦃ result => result = .Err (.ApplicationLayerError .MissingControlInformation) ⦄ := by
  apply wired_strict_application_error data payload frame _ admitted hasPayload
  simp [decodeStrictApplication, parse_application_layer_strict_afl, UserDataBlock.parse,
    core.slice.Slice.is_empty, empty, spec_ok]

private def noCiWire : List U8 := [0x68#u8, 2#u8, 2#u8, 0x68#u8, 8#u8, 1#u8, 9#u8, 0x16#u8]

theorem wired_strict_no_ci_example :
    parseStrictWired (Slice.from noCiWire (by simp [noCiWire]; scalar_tac))
      ⦃ result => result = .Err (.ApplicationLayerError .MissingControlInformation) ⦄ := by
  let payload := Slice.from ([] : List U8) (by simp)
  let frame := WiredFrame.LongFrame (.RspUd false false) (WiredFrames.wireAddress 1#u8) payload
  apply wired_strict_requires_ci _ payload frame
  · change WiredFrames.carries 8#u8 (.RspUd false false) (WiredFrames.wireAddress 1#u8) [] (.Ok frame)
    exact ⟨by decide, rfl, rfl, rfl⟩
  · rfl
  · rfl

#print axioms wired_strict_requires_ci
#print axioms wired_strict_no_ci_example

theorem wireless_payload_length_bound (wire : List U8) (frame : wireless_mbus_link_layer.WirelessFrame)
    (admitted : WirelessLink.agrees wire (.Ok frame)) : frame.data.val.length ≤ 246 := by
  by_cases empty : wire.length = 0
  · simp [WirelessLink.agrees, empty] at admitted
  by_cases one : wire.length = 1
  · simp [WirelessLink.agrees, one] at admitted
  simp only [WirelessLink.agrees, empty, one, ↓reduceIte] at admitted
  have maximum : wire[0]!.val < 256 := by scalar_tac
  obtain ⟨_, size, _, _, payload⟩ := admitted
  rw [payload, List.length_take, List.length_drop]
  omega

theorem wireless_ell_depth_bound (data : Slice U8) (frame : wireless_mbus_link_layer.WirelessFrame)
    (admitted : WirelessLink.agrees data.val (.Ok frame)) :
    ApplicationEntry.ellDepth frame.data.val ≤ 82 := by
  have bound := wireless_payload_length_bound data.val frame admitted
  have bytes := ApplicationEntry.ellDepth_bytes frame.data.val
  omega

theorem wired_ell_depth_bound (data input : Slice U8) (frame : WiredFrame)
    (admitted : (WiredFrames.predict data.val).agrees (.Ok frame)) (hasPayload : wiredPayload frame = some input) :
    ApplicationEntry.ellDepth input.val ≤ 84 := by
  have checked := spec_and (WiredFrames.payload_bound data) (WiredFrames.parse_exact data)
  obtain ⟨result, bound, unique⟩ := spec_exists checked
  have same := (unique _).mp admitted
  subst result
  have bytes := ApplicationEntry.ellDepth_bytes input.val
  cases frame <;> simp_all [wiredPayload, WiredFrames.payloadBound] <;> omega

theorem wireless_ell_depth_with_payload (data : Slice U8) (frame : wireless_mbus_link_layer.WirelessFrame)
    (ci : U8) (payload : List U8) (admitted : WirelessLink.agrees data.val (.Ok frame))
    (control : ci = 0x51#u8 ∨ ci = 0x78#u8)
    (chain : ApplicationEntry.EllChainEndingAt (ci :: payload) frame.data.val) :
    3 * ApplicationEntry.ellDepth frame.data.val + payload.length + 1 ≤ 246 ∧
      ApplicationEntry.ellDepth frame.data.val ≤ 81 := by
  have capacity := wireless_payload_length_bound data.val frame admitted
  have used := ApplicationEntry.ellDepth_leaf_bound _ _ chain
  have leaf : ApplicationEntry.ellDepth (ci :: payload) = 0 := by
    rcases control with rfl | rfl <;> simp [ApplicationEntry.ellDepth]
  simp only [leaf, Nat.mul_zero, Nat.add_zero, List.length_cons] at used
  omega

#print axioms wireless_ell_depth_with_payload
#print axioms wired_ell_depth_bound
#print axioms wireless_ell_depth_bound

private def repeatedEllI : Nat → List U8 → List U8
  | 0, leaf => leaf
  | depth + 1, leaf => 0x8C#u8 :: 0#u8 :: 0#u8 :: repeatedEllI depth leaf

private theorem repeatedEllI_chain (depth : Nat) (leaf : List U8) :
    ApplicationEntry.EllChainEndingAt leaf (repeatedEllI depth leaf) := by
  induction depth with
  | zero => exact .leaf
  | succ n ih => exact .prepend false [0#u8, 0#u8] _ rfl ih

private theorem repeatedEllI_depth (depth : Nat) (leaf : List U8) :
    ApplicationEntry.ellDepth (repeatedEllI depth leaf) = depth + ApplicationEntry.ellDepth leaf := by
  induction depth with
  | zero => simp [repeatedEllI]
  | succ n ih =>
    rw [show repeatedEllI (n + 1) leaf = ApplicationEntry.ellNestedCi false ::
      ([0#u8, 0#u8] ++ repeatedEllI n leaf) from rfl, ApplicationEntry.ellDepth_prepend _ _ _ rfl, ih]
    omega

set_option maxRecDepth 10000 in
theorem wired_ell_depth_attained :
    ∃ (data input : Slice U8) (frame : WiredFrame),
      (WiredFrames.predict data.val).agrees (.Ok frame) ∧ wiredPayload frame = some input ∧
      ApplicationEntry.ellDepth input.val = 84 ∧
      (parseStrictWired data ⦃ nestedEllFrameAgrees (· = frame) false [0#u8, 0#u8] [] ⦄) := by
  let bytes := repeatedEllI 84 [0x78#u8]
  let input := fixtureSlice bytes (by rw [U32.max_eq]; decide)
  let content := 8#u8 :: 3#u8 :: bytes
  let checksum := U8.ofNatCore (WiredChecksum.byteSum content % 256) (Nat.mod_lt _ (by decide))
  let data := fixtureSlice ([104#u8, 255#u8, 255#u8, 104#u8] ++ content ++ [checksum, 22#u8])
    (by rw [U32.max_eq]; decide)
  let frame := WiredFrame.LongFrame (.RspUd false false) (WiredFrames.wireAddress 3#u8) input
  have admitted : (WiredFrames.predict data.val).agrees (.Ok frame) := by
    have carried := WiredFrames.longFrame_payload data 255#u8 8#u8 3#u8 checksum bytes
      (.RspUd false false) rfl (by decide) rfl rfl
    obtain ⟨result, shape, predicted⟩ := spec_exists (spec_and carried (WiredFrames.parse_correct data))
    have same : result = .Ok frame := by
      cases result with
      | Err _ => cases shape
      | Ok got =>
        cases got <;> simp_all [WiredFrames.carries, frame, input, fixtureSlice, Slice.eq_iff]
    simpa only [same] using predicted
  refine ⟨data, input, frame, admitted, rfl, ?_, ?_⟩
  · change ApplicationEntry.ellDepth (repeatedEllI 84 [0x78#u8]) = 84
    rw [repeatedEllI_depth]
    simp [ApplicationEntry.ellDepth]
  · exact wired_strict_nested_ell_accepted data input frame false [0#u8, 0#u8] _ 0x78#u8 []
      admitted rfl rfl rfl (Or.inr rfl) (repeatedEllI_chain 83 [0x78#u8])

#print axioms wired_ell_depth_attained

private def wiredCi7aInput : Slice U8 :=
  fixtureSlice [0x68#u8, 7#u8, 7#u8, 0x68#u8, 8#u8, 1#u8, 0x7A#u8, 0#u8, 0#u8,
    0#u8, 0#u8, 0x83#u8, 0x16#u8] (by rw [U32.max_eq]; decide)

private def wiredCi7aTransport : Slice U8 :=
  fixtureSlice [0x7A#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by rw [U32.max_eq]; decide)

private def wiredCi7aFrame : WiredFrame :=
  .LongFrame (.RspUd false false) (WiredFrames.wireAddress 1#u8) wiredCi7aTransport

private def wiredCi7aResult : core.result.Result (MbusData WiredFrame) MbusError :=
  let empty : Slice U8 := .from [] (by simp)
  let header : ShortTplHeader := ⟨0x7A#u8, 0#u8, 0#u8, ⟨0#u16⟩⟩
  .Ok ⟨wiredCi7aFrame, some (.VariableDataStructureWithShortTplHeader none none header empty),
    some ⟨0#usize, empty, none⟩, none⟩

theorem wired_ci7a_short_transport_accepted :
    (parseWired wiredCi7aInput ⦃ result => result = wiredCi7aResult ⦄) ∧
    (parseStrictWired wiredCi7aInput ⦃ result => result = wiredCi7aResult ⦄) := by
  have admitted : (WiredFrames.predict wiredCi7aInput.val).agrees (.Ok wiredCi7aFrame) := by
    change WiredFrames.carries 8#u8 (.RspUd false false) (WiredFrames.wireAddress 1#u8)
      wiredCi7aTransport.val (.Ok wiredCi7aFrame)
    exact ⟨by decide, rfl, rfl, rfl⟩
  have supported : ShortTransportEntryProof.supported 0x7A#u8 := Or.inr (Or.inl rfl)
  have exactOutcome (truncated : core.result.Result (MbusData WiredFrame) MbusError → Prop)
      (result : core.result.Result (MbusData WiredFrame) MbusError)
      (decoded : shortTransportFrameAgrees (· = wiredCi7aFrame) 0x7A#u8
        [0#u8, 0#u8, 0#u8, 0#u8]
        truncated result) : result = wiredCi7aResult := by
    simp only [shortTransportFrameAgrees] at decoded
    obtain ⟨frame, header, payload, rfl, fields, bytes, rfl⟩ := decoded
    simp only [OmsShortTransport.agrees] at fields
    obtain ⟨control, access, status, config⟩ := fields
    have empty : payload = Slice.from [] (by simp) := (Slice.eq_iff _ _).2 bytes
    have zero : header.configuration_field.raw = 0#u16 := UScalar.eq_of_val_eq (by simpa using config)
    rcases header with ⟨_, _, _, ⟨_⟩⟩
    simp_all [wiredCi7aResult]

  constructor
  · exact spec_mono (wired_compatible_short_transport_correct wiredCi7aInput wiredCi7aTransport
      wiredCi7aFrame 0x7A#u8 [0#u8, 0#u8, 0#u8, 0#u8] admitted rfl rfl supported) (exactOutcome _)
  · exact spec_mono (wired_strict_short_transport_correct wiredCi7aInput wiredCi7aTransport
      wiredCi7aFrame 0x7A#u8 [0#u8, 0#u8, 0#u8, 0#u8] admitted rfl rfl supported) (exactOutcome _)

#print axioms wired_ci7a_short_transport_accepted

private def wiredResetInput : Slice U8 :=
  fixtureSlice [0x68#u8, 3#u8, 3#u8, 0x68#u8, 0x53#u8, 1#u8, 0x50#u8, 0xA4#u8, 0x16#u8]
    (by rw [U32.max_eq]; decide)

private def wiredResetPayload : Slice U8 :=
  fixtureSlice [0x50#u8] (by rw [U32.max_eq]; decide)

private def wiredResetFrame : WiredFrame :=
  .ControlFrame (.SndUd false) (WiredFrames.wireAddress 1#u8) wiredResetPayload

theorem wired_parameterless_reset_insufficient_data :
    (parseWired wiredResetInput ⦃ result => result = .Ok ⟨wiredResetFrame, none, none, some .InsufficientData⟩ ⦄) ∧
    (parseStrictWired wiredResetInput ⦃ result => result = .Err (.ApplicationLayerError .InsufficientData) ⦄) := by
  have admitted : (WiredFrames.predict wiredResetInput.val).agrees (.Ok wiredResetFrame) := by
    change WiredFrames.carries 0x53#u8 (.SndUd false) (WiredFrames.wireAddress 1#u8)
      wiredResetPayload.val (.Ok wiredResetFrame)
    exact ⟨rfl, rfl, rfl, rfl⟩
  constructor
  · apply wired_application_error wiredResetInput wiredResetPayload wiredResetFrame _ admitted rfl
    change ApplicationEntry.parse wiredResetPayload ⦃ result => result = .Err .InsufficientData ⦄
    rw [ApplicationEntry.reset_short_correct _ rfl]
    exact (spec_ok _).2 rfl
  · apply wired_strict_application_error wiredResetInput wiredResetPayload wiredResetFrame _ admitted rfl
    have wire : wiredResetPayload.val = [0x50#u8] := rfl
    have control : ControlInformation.from 0x50#u8 = ok (.Ok .ResetAtApplicationLevel) := rfl
    simp [decodeStrictApplication, parse_application_layer_strict_afl, UserDataBlock.parse,
      core.slice.Slice.is_empty, Slice.index_usize, core.slice.Slice.get,
      wire, control, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, spec_ok]

#print axioms wired_parameterless_reset_insufficient_data

namespace AflTransportBoundary

open m_bus_core.authentication


private theorem no_length_header (input : Slice U8) (model : AflHeaderProof.HeaderFields)
    (decoded : AflHeaderProof.expected input.val = .Ok model) (absent : model.messageLength = none) :
    ∃ header, AuthenticationHeader.parse input = ok (.Ok header) ∧
      AuthenticationHeader.parse_strict input = ok (.Ok header) ∧
      header.transport.val = model.transport := by
  have checked := AflHeaderProof.parse_correct input
  cases read : AuthenticationHeader.parse input using Result.cases with
  | ret value =>
    rw [read, spec_ok, decoded] at checked
    cases value with
    | Err error =>
      change core.result.Result.Err error = core.result.Result.Ok model at checked
      contradiction
    | Ok header =>
      change core.result.Result.Ok
        (AflHeaderProof.HeaderFields.mk header.message_control header.key_information header.message_counter
          header.message_length header.mac.val header.transport.val) = core.result.Result.Ok model at checked
      have fields := core.result.Result.Ok.inj checked
      exact ⟨header, rfl, AflHeaderProof.parse_strict_preserves_no_message_length input header read
        ((congrArg AflHeaderProof.HeaderFields.messageLength fields).trans absent),
        congrArg AflHeaderProof.HeaderFields.transport fields⟩
  | vis effect continuation => simp [read] at checked
  | div => simp [read] at checked

theorem application (input transport : Slice U8) (tail : List U8)
    (model : AflHeaderProof.HeaderFields) (wire : input.val = 0x90#u8 :: tail)
    (decoded : AflHeaderProof.expected input.val = .Ok model) (absent : model.messageLength = none)
    (transportWire : transport.val = model.transport) :
    decodeApplication input = UserDataBlock.parse_authenticated_transport input transport false ∧
    decodeStrictApplication input = UserDataBlock.parse_authenticated_transport input transport true := by
  obtain ⟨header, compatible, strict, rest⟩ := no_length_header input model decoded absent
  have same : header.transport = transport := (Slice.eq_iff _ _).2 (rest.trans transportWire.symm)
  constructor
  · unfold decodeApplication UserDataBlock.Insts.CoreConvertTryFromSharedASliceU8ApplicationLayerError.try_from
      UserDataBlock.parse
    simp [core.slice.Slice.is_empty, Slice.index_usize, wire, UserDataBlock.parse_authenticated, compatible,
      core.result.Result.Insts.CoreOpsTry.branch, same]
  · rw [decodeStrictApplication, ApplicationEntry.strict_afl_uses_header input tail wire, strict]
    simp [same]

def compatibleAgrees (frame : F) (post : ApplicationResult → Prop)
    (result : core.result.Result (MbusData F) MbusError) : Prop :=
  ∃ application, post application ∧ result = .Ok (assemble frame (some application))

def strictAgrees (frame : F) (post : ApplicationResult → Prop)
    (result : core.result.Result (MbusData F) MbusError) : Prop :=
  ∃ application, post application ∧ result = assembleStrict frame application

theorem wired (data input transport : Slice U8) (frame : WiredFrame) (tail : List U8)
    (model : AflHeaderProof.HeaderFields) (admitted : (WiredFrames.predict data.val).agrees (.Ok frame))
    (hasPayload : wiredPayload frame = some input) (wire : input.val = 0x90#u8 :: tail)
    (decoded : AflHeaderProof.expected input.val = .Ok model) (absent : model.messageLength = none)
    (transportWire : transport.val = model.transport) (post : Bool → ApplicationResult → Prop) :
    ((UserDataBlock.parse_authenticated_transport input transport false ⦃ post false ⦄) →
      parseWired data ⦃ compatibleAgrees frame (post false) ⦄) ∧
    ((UserDataBlock.parse_authenticated_transport input transport true ⦃ post true ⦄) →
      parseStrictWired data ⦃ strictAgrees frame (post true) ⦄) := by
  obtain ⟨compatible, strict⟩ := application input transport tail model wire decoded absent transportWire
  exact ⟨fun checked => wired_compatible_payload data input frame _ admitted hasPayload (compatible.symm ▸ checked),
    fun checked => wired_strict_payload data input frame _ admitted hasPayload (strict.symm ▸ checked)⟩

theorem wireless (data transport : Slice U8) (frame : wireless_mbus_link_layer.WirelessFrame) (tail : List U8)
    (model : AflHeaderProof.HeaderFields) (admitted : WirelessLink.agrees data.val (.Ok frame))
    (wire : frame.data.val = 0x90#u8 :: tail) (decoded : AflHeaderProof.expected frame.data.val = .Ok model)
    (absent : model.messageLength = none) (transportWire : transport.val = model.transport)
    (post : Bool → ApplicationResult → Prop) :
    ((UserDataBlock.parse_authenticated_transport frame.data transport false ⦃ post false ⦄) →
      parseWireless data ⦃ compatibleAgrees frame (post false) ⦄) ∧
    ((UserDataBlock.parse_authenticated_transport frame.data transport true ⦃ post true ⦄) →
      parseStrictWireless data ⦃ strictAgrees frame (post true) ⦄) := by
  obtain ⟨compatible, strict⟩ := application frame.data transport tail model wire decoded absent transportWire
  exact ⟨fun checked => wireless_compatible_admitted_payload data frame _ admitted (compatible.symm ▸ checked),
    fun checked => wireless_strict_admitted_payload data frame _ admitted (strict.symm ▸ checked)⟩

#print axioms application
#print axioms wired
#print axioms wireless

end AflTransportBoundary

end ParserProof
