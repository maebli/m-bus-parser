import ProductionMode13RecordsProof
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.m_bus_core
open m_bus_application_layer.application_message m_bus_application_layer.m_bus_core.decryption.mode13

namespace ProductionMode13Access

def isMode13 (field : ConfigurationField) : Prop :=
  field.raw.val / 256 % 32 = 13

instance (field : ConfigurationField) : Decidable (isMode13 field) := by
  unfold isMode13
  infer_instance

private def securityGuard (field : ConfigurationField) : Result Bool := do
  let mode ← field.security_mode
  core.cmp.PartialEq.ne.trait_default SecurityMode.Insts.CoreCmpPartialEqSecurityMode mode .SpecificUsage13

private def modeByte (n : Fin 32) : U8 :=
  ⟨⟨n.val, by have := n.isLt; change n.val < 256; omega⟩⟩

private theorem mode_bits (bits : U8) (small : bits.val < 32) :
    (do
      let mode ← SecurityMode.from_bits bits
      core.cmp.PartialEq.ne.trait_default SecurityMode.Insts.CoreCmpPartialEqSecurityMode mode .SpecificUsage13)
      = ok (decide (bits.val ≠ 13)) := by
  simp only [SecurityMode.from_bits, lift, bind_ok]
  generalize eq : bits &&& 31#u8 = masked
  have value : masked.val = bits.val := by
    rw [← eq]
    change bits.val &&& 31 = bits.val
    rw [Nat.and_two_pow_sub_one_eq_mod (n := 5), Nat.mod_eq_of_lt small]
  rw [← value]
  let index : Fin 32 := ⟨masked.val, by omega⟩
  have maskedEq : masked = modeByte index := rfl
  rw [maskedEq]
  generalize index = n
  fin_cases n <;> simp [modeByte, core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default, SecurityMode.Insts.CoreCmpPartialEqSecurityMode.eq,
    SecurityMode.read_discriminant] <;> (conv => lhs; cbv)

private theorem mode_guard (field : ConfigurationField) :
    securityGuard field = ok (decide (¬ isMode13 field)) := by
  unfold securityGuard ConfigurationField.security_mode isMode13
  simp only [lift, bind_ok]
  have shift : (field.raw >>> 8#i32) ⦃ shifted => shifted.val = field.raw.val >>> 8 ⦄ := by step; assumption
  cases shiftedEq : (field.raw >>> 8#i32) using Result.cases <;>
    simp [shiftedEq, spec_ok] at shift ⊢
  rename_i shifted
  have shifted_spec := shift
  let bits := UScalar.cast .U8 (shifted &&& 31#u16)
  have value : bits.val = field.raw.val / 256 % 32 := by
    simp [bits, UScalar.cast_val_eq, shifted_spec, Nat.shiftRight_eq_div_pow,
      Nat.and_two_pow_sub_one_eq_mod (n := 5)]
    omega
  rw [← value]
  exact mode_bits bits (by omega)

private theorem guard_bind {α : Type} (field : ConfigurationField) (f : Bool → Result α) :
    (do
      let mode ← field.security_mode
      let guard ← core.cmp.PartialEq.ne.trait_default SecurityMode.Insts.CoreCmpPartialEqSecurityMode mode .SpecificUsage13
      f guard) = f (decide (¬ isMode13 field)) := by
  calc
    _ = Std.bind (securityGuard field) f := by
      unfold securityGuard
      change Std.bind field.security_mode (fun mode => Std.bind _ f) =
        Std.bind (Std.bind field.security_mode _) f
      exact (bind_assoc field.security_mode
        (fun mode => core.cmp.PartialEq.ne.trait_default
          SecurityMode.Insts.CoreCmpPartialEqSecurityMode mode .SpecificUsage13) f).symm
    _ = f (decide (¬ isMode13 field)) := by rw [mode_guard, bind_ok]

def transport : UserDataBlock → Option (ShortTplHeader × Slice U8)
  | .VariableDataStructureWithLongTplHeader _ _ header body => some (header.short_tpl_header, body)
  | .VariableDataStructureWithShortTplHeader _ _ header body => some (header, body)
  | .ApplicationMessage message =>
    match message.transport_header with
    | .None => none
    | .Short header => some (header, message.payload)
    | .Long header => some (header.short_tpl_header, message.payload)
  | _ => none

theorem transport_exact (block : UserDataBlock) :
    block.proof_mode13_transport = ok (transport block) := by
  cases block <;> try rfl
  rename_i msg
  cases h : msg.transport_header <;> simp [transport, UserDataBlock.proof_mode13_transport,
    h]

def coreOutcome (field : ConfigurationField) (data : Slice U8) :
    core.result.Result Mode13Payload Mode13Error :=
  if ¬ isMode13 field ∨ (field.raw.val &&& 8192) ≠ 0 ∨ field.raw.val % 256 ≠ 255 then
    .Err .InvalidConfiguration
  else
    match data.val with
    | [] => .Err .IncompleteRecord
    | extension :: records =>
      if extension.val > 1 then .Err .InvalidConfiguration
      else if records.isEmpty then .Err .IncompleteRecord
      else
        match ProductionMode13Records.validate records (decide (extension = 0#u8)) with
        | .Err error => .Err error
        | .Ok _ => .Ok ⟨data.drop 1#usize, decide (extension = 0#u8)⟩

private theorem lower_exact (field : ConfigurationField) :
    field.mode_specific_lower = ok (U8.ofNat (field.raw.val % 256) (by change field.raw.val % 256 ≤ 255; omega)) := by
  unfold ConfigurationField.mode_specific_lower
  simp only [lift, bind_ok]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  simp [UScalar.cast_val_eq, Nat.and_two_pow_sub_one_eq_mod (n := 8)]

set_option linter.unusedSimpArgs false in
theorem core_exact (field : ConfigurationField) (data : Slice U8) :
    Mode13Payload.parse field data = ok (coreOutcome field data) := by
  unfold Mode13Payload.parse coreOutcome
  rw [guard_bind]
  by_cases mode : isMode13 field
  · by_cases reserved : (field.raw.val &&& 8192) ≠ 0
    · simp [mode, reserved, ConfigurationField.impl.raw, lift]
    · by_cases lower : field.raw.val % 256 = 255
      · rcases bytes : data.val with _ | ⟨extension, _ | ⟨first, rest⟩⟩
        all_goals
          simp [mode, reserved, lower, lower_exact, ConfigurationField.impl.raw, lift, bytes,
            core.slice.Slice.is_empty, Slice.length, Slice.index_usize,
            core.slice.index.SliceIndexRangeFromUsizeSlice.index, ProductionMode13Records.validation_exact]
        all_goals
          split <;> simp_all
        all_goals
          split <;> simp_all [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        split <;> simp_all
      · simp [mode, reserved, lower, lower_exact, ConfigurationField.impl.raw, lift]
  · simp [mode]

def publicOutcome (block : UserDataBlock) :
    core.result.Result (Option Mode13Payload) Mode13Error :=
  match transport block with
  | none => .Ok none
  | some (header, data) =>
    if isMode13 header.configuration_field then
      match coreOutcome header.configuration_field data with
      | .Err error => .Err error
      | .Ok payload =>
        if payload.channel_request && header.control_information != 95#u8 then .Err .InvalidConfiguration
        else .Ok (some payload)
    else .Ok none

private def finish (header : ShortTplHeader) (data : Slice U8) (b : Bool) :
    Result (core.result.Result (Option Mode13Payload) Mode13Error) :=
  if b then ok (core.result.Result.Ok (none : Option Mode13Payload))
  else do
    let r ← Mode13Payload.parse header.configuration_field data
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | .Continue mp => do
      let req ← mp.is_channel_request
      if req then
        if header.control_information != 95#u8 then ok (core.result.Result.Err Mode13Error.InvalidConfiguration)
        else ok (core.result.Result.Ok (some mp))
      else ok (core.result.Result.Ok (some mp))
    | .Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option Mode13Payload) (core.convert.FromSame Mode13Error) residual

theorem public_exact (block : UserDataBlock) : block.mode13_payload = ok (publicOutcome block) := by
  unfold UserDataBlock.mode13_payload publicOutcome
  rw [transport_exact, bind_ok]
  cases setup : transport block with
  | none => rfl
  | some pair =>
    obtain ⟨header, data⟩ := pair
    change (do
      let sm ← header.configuration_field.security_mode
      let b ← core.cmp.PartialEq.ne.trait_default SecurityMode.Insts.CoreCmpPartialEqSecurityMode sm .SpecificUsage13
      finish header data b) = _
    refine (guard_bind header.configuration_field (finish header data)).trans ?_
    unfold finish
    by_cases mode : isMode13 header.configuration_field
    · simp only [mode, not_true_eq_false, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte, core_exact]
      cases coreOutcome header.configuration_field data with
      | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok payload =>
        cases request : payload.channel_request <;> simp [request, Mode13Payload.is_channel_request,
          core.result.Result.Insts.CoreOpsTry.branch]
        split <;> rfl
    · simp [mode]

#print axioms public_exact

end ProductionMode13Access
