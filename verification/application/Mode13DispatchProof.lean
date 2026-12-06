import Mode13Dispatch

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_core m_bus_core.decryption.mode13

theorem mode13_without_transport (block : UserDataBlock)
    (transport : block.transport_payload = ok none) :
    block.mode13_payload = ok (.Ok none) := by
  simp [UserDataBlock.mode13_payload, transport]

theorem mode13_security_bits (field : ConfigurationField)
    (bits : field.raw.val / 256 % 32 = 13) :
    field.security_mode = ok .SpecificUsage13 := by
  suffices spec : field.security_mode ⦃ mode => mode = .SpecificUsage13 ⦄ by
    cases result : field.security_mode <;> simp_all [spec_ok, spec_div]
  unfold ConfigurationField.security_mode
  step
  simp [lift]
  have mask : i.val &&& 31 = i.val % 32 := Nat.and_two_pow_sub_one_eq_mod _ 5
  have bitValue : (UScalar.cast .U8 (i &&& 31#u16)).val = 13 := by
    simp only [UScalar.cast_val_eq]
    change (i.val &&& 31) % 256 = 13
    rw [mask, i_post, Nat.shiftRight_eq_div_pow]
    change (field.raw.val / 256 % 32) % 256 = 13
    rw [bits]
  have byte : UScalar.cast .U8 (i &&& 31#u16) = 13#u8 := by scalar_tac
  rw [byte]
  have decoded : SecurityMode.from_bits 13#u8 = ok .SpecificUsage13 := by
    have masked : (13#u8 &&& 31#u8) = 13#u8 := by decide
    simp [SecurityMode.from_bits, lift, masked]; rfl
  rw [decoded]
  exact (spec_ok _).2 rfl

theorem mode13_other_security_mode (block : UserDataBlock) (header : ShortTplHeader)
    (data : Slice U8) (mode : SecurityMode)
    (transport : block.transport_payload = ok (some (header, data)))
    (security : header.configuration_field.security_mode = ok mode)
    (different : mode ≠ .SpecificUsage13) :
    block.mode13_payload = ok (.Ok none) := by
  cases mode <;>
    simp_all [UserDataBlock.mode13_payload, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, SecurityMode.Insts.CoreCmpPartialEqSecurityMode.eq,
      SecurityMode.read_discriminant]

theorem mode13_parsed_transport (block : UserDataBlock) (header : ShortTplHeader)
    (data : Slice U8) (outcome : core.result.Result Mode13Payload Mode13Error)
    (transport : block.transport_payload = ok (some (header, data)))
    (bits : header.configuration_field.raw.val / 256 % 32 = 13)
    (parsed : Mode13Payload.parse header.configuration_field data = ok outcome) :
    block.mode13_payload = ok
      (match outcome with
      | .Err error => .Err error
      | .Ok payload =>
        if payload.channel_request && header.control_information != 95#u8
        then .Err .InvalidConfiguration
        else .Ok (some payload)) := by
  have security := mode13_security_bits header.configuration_field bits
  cases outcome with
  | Ok payload =>
    cases channel : payload.channel_request <;>
      simp [UserDataBlock.mode13_payload, transport, security,
        core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        SecurityMode.Insts.CoreCmpPartialEqSecurityMode.eq, parsed,
        core.result.Result.Insts.CoreOpsTry.branch, Mode13Payload.is_channel_request, channel]
    split <;> rfl
  | Err error =>
    simp [UserDataBlock.mode13_payload, transport, security,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      SecurityMode.Insts.CoreCmpPartialEqSecurityMode.eq, parsed,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

#print axioms mode13_without_transport
#print axioms mode13_security_bits
#print axioms mode13_other_security_mode
#print axioms mode13_parsed_transport
