import Mode7Suffix
import Mode7LiveWidth

open Aeneas Aeneas.Std Result WP m_bus_core m_bus_core.decryption
open m_bus_core.decryption.mode7

namespace Mode7Preflight

abbrev Plan := core.result.Result (Slice U8 × Usize) DecryptionError

def macWidth (control : U8) : Option Usize :=
  match control.val % 16 with
  | 5 => some 8#usize
  | 6 => some 12#usize
  | 7 => some 16#usize
  | _ => none

theorem mac_width_exact (control : U8) : proof_mac_width control = ok (macWidth control) := by
  simp only [proof_mac_width, lift, bind_ok, macWidth]
  have mask : (control &&& 15#u8).val = control.val % 16 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod control.val 4
  rw [← mask]
  generalize masked : control &&& 15#u8 = byte
  split <;> try rfl
  rename_i not5 not6 not7
  have n5 : byte.val ≠ 5 := fun n => not5 (UScalar.eq_of_val_eq n)
  have n6 : byte.val ≠ 6 := fun n => not6 (UScalar.eq_of_val_eq n)
  have n7 : byte.val ≠ 7 := fun n => not7 (UScalar.eq_of_val_eq n)
  split <;> simp_all

private def modeSeven : SecurityMode → Bool
  | .AesCbc128IvZero => true
  | _ => false

private theorem is_mode_seven (mode : SecurityMode) :
    core.cmp.PartialEq.ne.trait_default SecurityMode.Insts.CoreCmpPartialEqSecurityMode
      mode .AesCbc128IvZero = ok (!modeSeven mode) := by
  cases mode <;> simp [SecurityMode.Insts.CoreCmpPartialEqSecurityMode.eq, SecurityMode.read_discriminant,
    modeSeven, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]

private def makePlan (payload : Mode7Payload) (data : Slice U8) : Result Plan := do
  let length ← proof_encrypted_length payload.configuration data.len
  match length with
  | .Ok width => ok (.Ok (data, width))
  | .Err error => ok (.Err error)

private def checkKey (payload : Mode7Payload) (extension version : U8) (data : Slice U8) : Result Plan := do
  match payload.authentication.key_information with
  | none => makePlan payload data
  | some info =>
    if info.val % 256 ≠ extension.val &&& 63 then ok (.Err .UnsupportedConfiguration)
    else if extension.val &&& 64 = 0 then makePlan payload data
    else
      let high ← info >>> 8#i32
      if high.val ≠ version.val then ok (.Err .UnsupportedConfiguration)
      else makePlan payload data

private def fromData (payload : Mode7Payload) : Result Plan :=
  match payload.data.val with
  | [] => ok (.Err .InvalidDataLength)
  | extension :: rest =>
    if extension.val &&& 176 ≠ 16 then ok (.Err .UnsupportedConfiguration)
    else if extension.val &&& 64 = 0 then checkKey payload extension 0#u8 (payload.data.drop 1#usize)
    else match rest with
      | [] => ok (.Err .InvalidDataLength)
      | version :: _ => checkKey payload extension version ((payload.data.drop 1#usize).drop 1#usize)

def expected (payload : Mode7Payload) : Result Plan := do
  match macWidth payload.authentication.message_control with
  | none => ok (.Err .UnsupportedConfiguration)
  | some width =>
    if payload.authentication.mac.val.length ≠ width.val ||
        payload.authentication.message_control.val &&& 160 ≠ 32 then ok (.Err .UnsupportedConfiguration)
    else if !modeSeven payload.context.security_mode then ok (.Err (.UnsupportedMode payload.context.security_mode))
    else
      let mode ← payload.configuration.security_mode
      if !modeSeven mode || payload.configuration.raw.val &&& 8192 ≠ 0 ||
          payload.context.identification_number.val > 99999999 then ok (.Err .UnsupportedConfiguration)
      else if payload.data.val.length ≤ payload.authentication.transport.val.length ∧
          payload.authentication.transport.val.drop
            (payload.authentication.transport.val.length - payload.data.val.length) = payload.data.val then
        fromData payload
      else ok (.Err .UnsupportedConfiguration)

set_option linter.unusedSimpArgs false in
theorem exact (payload : Mode7Payload) : payload.proof_prepare = expected payload := by
  unfold Mode7Payload.proof_prepare expected
  rw [mac_width_exact, bind_ok]
  cases width : macWidth payload.authentication.message_control with
  | none => rfl
  | some count =>
    simp [lift, Slice.len, is_mode_seven, ConfigurationField.impl.raw]
    by_cases mac : payload.authentication.mac.val.length = count.val <;> simp [mac]
    by_cases valid : payload.authentication.message_control.val &&& 160 = 32 <;> simp [valid]
    cases mode : modeSeven payload.context.security_mode <;> simp [mode]
    congr 1
    funext mode
    simp [is_mode_seven, lift, ConfigurationField.impl.raw, Mode7Suffix.suffix_exact]
    cases modeSeven mode <;> simp
    by_cases conf : payload.configuration.raw.val &&& 8192 = 0 <;> simp [conf]
    by_cases ident : 99999999 < payload.context.identification_number.val <;>
      simp [ident, Nat.le_of_not_gt]
    by_cases hasSuffix : payload.data.val.length ≤ payload.authentication.transport.val.length ∧
      payload.authentication.transport.val.drop
        (payload.authentication.transport.val.length - payload.data.val.length) = payload.data.val <;>
      simp [hasSuffix]
    unfold fromData
    rcases bytes : payload.data.val with _ | ⟨extension, _ | ⟨version, rest⟩⟩
    all_goals
      simp [bytes, core.slice.Slice.is_empty, Slice.len, Slice.length, Slice.index_usize, lift,
        core.slice.index.SliceIndexRangeFromUsizeSlice.index]
    all_goals
      unfold checkKey makePlan
      cases payload.authentication.key_information <;> simp [lift, UScalar.cast_val_eq, Slice.len, bytes]
      split_ifs <;> simp_all [Slice.len]
      all_goals rfl

#print axioms mac_width_exact
#print axioms exact

end Mode7Preflight
