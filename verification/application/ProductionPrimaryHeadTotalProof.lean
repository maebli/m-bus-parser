import ProductionPrimaryVifProof
import ProductionVifRowInfo

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.value_information m_bus_application_layer.data_information

namespace ProductionPrimaryVif

private theorem unsupported_primary (ext : Bool) (first second : Option U8) :
    head_vif_info ⟨if ext then 239#u8 else 111#u8⟩ first second =
      ok (.Err (.Unimplemented (toStr "Primary value information unit codes (partial)"))) := by
  cases ext <;> simp +decide [head_vif_info, ValueInformationCoding.Insts.CoreConvertFromShared0ValueInformationField.from, proof_primary_vif, proof_primary_parameters, lift, bind_ok, UScalar.le_equiv]

private theorem empty_primary (first second : Option U8) :
    head_vif_info ⟨123#u8⟩ first second = ok (.Ok VifInfo.EMPTY) := by
  simp +decide [head_vif_info, ValueInformationCoding.Insts.CoreConvertFromShared0ValueInformationField.from, proof_primary_vif, proof_primary_parameters, lift, bind_ok, UScalar.le_equiv]
  rw [show 123#u8 &&& 127#u8 = 123#u8 by decide]
  rfl

def primaryOutcome (code : Nat) (result : core.result.Result VifInfo DataInformationError) : Prop :=
  if code = 111 then result = .Err (.Unimplemented (toStr "Primary value information unit codes (partial)"))
  else if code = 123 then result = .Ok VifInfo.EMPTY
  else match result with
    | .Err _ => False
    | .Ok row => agrees code row

theorem complete_head (byte : U8) (first second : Option U8)
    (primary : byte.val % 128 ≤ 123) (notAlternate : byte.val ≠ 251) :
    head_vif_info ⟨byte⟩ first second ⦃ primaryOutcome (byte.val % 128) ⦄ := by
  have bound : byte.val < 256 := by scalar_tac
  by_cases missing : byte.val % 128 = 111
  · have alternatives : byte = 111#u8 ∨ byte = 239#u8 := by
      simp only [UScalar.eq_equiv]
      change byte.val = 111 ∨ byte.val = 239
      omega
    rcases alternatives with rfl | rfl
    · rw [show head_vif_info ⟨111#u8⟩ first second = _ from unsupported_primary false first second, spec_ok]
      rfl
    · rw [show head_vif_info ⟨239#u8⟩ first second = _ from unsupported_primary true first second, spec_ok]
      rfl
  by_cases empty : byte.val % 128 = 123
  · have exactByte : byte = 123#u8 := by apply UScalar.eq_of_val_eq; change byte.val = 123; omega
    subst byte
    rw [empty_primary, spec_ok]
    rfl
  have admitted : admits byte := ⟨by omega, missing⟩
  unfold primaryOutcome
  simp only [ite_eq_right missing, ite_eq_right empty]
  exact primary_table byte admitted first second

def expectedPrimary (byte : U8) : core.result.Result VifInfo DataInformationError :=
  let code := byte.val % 128
  if code = 111 then .Err (.Unimplemented (toStr "Primary value information unit codes (partial)"))
  else if code = 123 then .Ok VifInfo.EMPTY
  else .Ok (rowInfo (ordinary code))

private theorem predicted (byte : U8) (result : core.result.Result VifInfo DataInformationError)
    (matched : primaryOutcome (byte.val % 128) result) : result = expectedPrimary byte := by
  unfold primaryOutcome at matched
  unfold expectedPrimary
  split at matched <;> rename_i reserved
  · simpa only [reserved, ite_true] using matched
  simp only [ite_eq_right reserved]
  split at matched <;> rename_i empty
  · simpa only [empty, ite_true] using matched
  simp only [ite_eq_right empty]
  cases result with
  | Err _ => contradiction
  | Ok info =>
    exact congrArg core.result.Result.Ok (rowInfo_eq info _ matched.1 matched.2)

theorem head_eq_expected (byte : U8) (first second : Option U8)
    (primary : byte.val % 128 ≤ 123) (notAlternate : byte.val ≠ 251) :
    head_vif_info ⟨byte⟩ first second = ok (expectedPrimary byte) := by
  have exactHead := complete_head byte first second primary notAlternate
  cases ran : head_vif_info ⟨byte⟩ first second with
  | ret result =>
    have matched : primaryOutcome (byte.val % 128) result := by simpa [ran, spec_ok] using exactHead
    rw [predicted byte result matched]
  | div => simp [ran] at exactHead
  | vis error next => rw [ran, spec_vis] at exactHead; exact exactHead.elim

#print axioms complete_head
#print axioms head_eq_expected

end ProductionPrimaryVif
