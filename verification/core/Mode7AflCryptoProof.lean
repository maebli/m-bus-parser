import Mode7EncryptedCompositionProof
import Mode7Bcd

open Aeneas Aeneas.Std Result WP m_bus_core m_bus_core.decryption
open m_bus_core.decryption.mode7

namespace Mode7AflCrypto

def derivationBytes (constant : U8) (counter : U32) (identification : Array U8 4#usize) :
    List U8 :=
  [constant] ++ (core.num.U32.to_le_bytes counter).val ++ identification.val ++ List.replicate 7 7#u8

private theorem four (xs : List U8) (width : xs.length = 4) :
    xs = [xs[0]!, xs[1]!, xs[2]!, xs[3]!] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩ <;> simp_all

private theorem getArray (xs : Array U8 4#usize) (i : Usize) (h : i.val < 4) :
    Array.index_usize xs i = ok (xs.val[i.val]!) := by
  have bound : i.val < xs.val.length := by simpa using h
  simp [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem bound,
    getElem!_pos xs.val i.val bound]

noncomputable def derive : Mode7CipherRoute.Derive :=
  fun key constant counter identifier => do
    let identification ← decimal_to_bcd identifier
    afl.proof_aes_cmac_derive key (Array.make 16#usize
      (derivationBytes constant counter identification) (by simp [derivationBytes]))

theorem derive_exact : afl.ephemeral_key = derive := by
  funext key constant counter identifier
  unfold afl.ephemeral_key derive
  simp only [lift, bind_ok]
  congr 1
  funext identification
  simp (disch := decide) only [getArray, bind_ok]
  congr 1
  apply Aeneas.Std.Array.ext
  simp only [Array.make_val, derivationBytes]
  conv_rhs =>
    rw [four (core.num.U32.to_le_bytes counter).val (by simp), four identification.val (by simp)]
  rfl

def macWidth (messageControl : U8) : Option Nat :=
  let low := messageControl.val % 16
  if low = 5 then some 8
  else if low = 6 then some 12
  else if low = 7 then some 16
  else none

noncomputable def verify : Mode7Worker.VerifyMac :=
  fun authentication key identifier fromMeter => do
    match macWidth authentication.message_control with
    | none => ok (.Err .UnsupportedConfiguration)
    | some width =>
      if authentication.mac.val.length != width then ok (.Err .InvalidDataLength)
      else
        let derived ← derive key (if fromMeter then 1#u8 else 17#u8)
          authentication.message_counter identifier
        match derived with
        | .Err error => ok (.Err error)
        | .Ok key =>
          afl.proof_aes_cmac_verify key (Array.make 1#usize [authentication.message_control])
            (core.num.U32.to_le_bytes authentication.message_counter)
            (authentication.message_length.map core.num.U16.to_le_bytes)
            authentication.transport authentication.mac

set_option linter.unusedSimpArgs false in
theorem verify_exact : afl.verify_afl_cmac = verify := by
  funext authentication key identifier fromMeter
  unfold afl.verify_afl_cmac verify macWidth
  rw [derive_exact]
  have masked : (authentication.message_control &&& 15#u8).val =
      authentication.message_control.val % 16 := by
    simp [Nat.and_two_pow_sub_one_eq_mod (n := 4)]
  rw [← masked]
  simp only [lift, bind_ok]
  generalize authentication.message_control &&& 15#u8 = low
  have v5 : (5#8#uscalar : U8).val = 5 := rfl
  have v6 : (6#8#uscalar : U8).val = 6 := rfl
  have v7 : (7#8#uscalar : U8).val = 7 := rfl
  split
  case h_4 =>
    rename_i notFive notSix notSeven
    have five : low.val ≠ 5 := fun h => notFive (UScalar.eq_of_val_eq h)
    have six : low.val ≠ 6 := fun h => notSix (UScalar.eq_of_val_eq h)
    have seven : low.val ≠ 7 := fun h => notSeven (UScalar.eq_of_val_eq h)
    simp [five, six, seven]
  all_goals
    cases direction : fromMeter <;> cases length : authentication.message_length <;>
      simp [direction, length, Slice.len, v5, v6, v7] <;>
      split <;> try rfl
  all_goals
    congr 1
    funext result
    cases result <;> rfl

theorem derivation_framing (key : Slice U8) (constant : U8) (counter identifier : U32) :
    ∃ block : Array U8 16#usize,
      block.val.map (fun byte => byte.val) =
        [constant.val] ++ (core.num.U32.to_le_bytes counter).val.map (fun byte => byte.val) ++
          DecimalBcd.packedBytes 4 identifier.val ++ List.replicate 7 7 ∧
      afl.ephemeral_key key constant counter identifier = afl.proof_aes_cmac_derive key block := by
  obtain ⟨identification, packed, digits⟩ := DecimalBcd.decimal_to_bcd_value identifier
  let block := Array.make 16#usize (derivationBytes constant counter identification) (by simp [derivationBytes])
  refine ⟨block, ?_, ?_⟩
  · simp [block, derivationBytes, digits]
  · rw [derive_exact]
    simp [derive, packed, block, bind_ok]

theorem public_exact {K : Type} (keys : KeyProvider K)
    (payload : Mode7Payload) (provider : K) (output : Slice U8) :
    payload.decrypt_into keys provider output =
      Mode7Worker.expected keys Mode7Preflight.expected verify
        (Mode7CipherRoute.expected derive decrypt_aes_cbc_into Mode7Payload.proof_finish_plain)
        payload provider output :=
  Mode7EncryptedComposition.public_exact keys verify derive decrypt_aes_cbc_into
    verify_exact derive_exact rfl payload provider output

#print axioms derive_exact
#print axioms derivation_framing
#print axioms verify_exact
#print axioms public_exact

end Mode7AflCrypto
