import ProductionMode10Worker

open Aeneas Aeneas.Std Result WP m_bus_core m_bus_core.decryption
open m_bus_core.decryption.mode10

namespace Mode10Preflight

abbrev Plan := core.result.Result ProofMode10 DecryptionError

private def modeTen : SecurityMode → Bool
  | .AesCcm128 => true
  | _ => false

private theorem is_mode_ten (mode : SecurityMode) :
    core.cmp.PartialEq.ne.trait_default SecurityMode.Insts.CoreCmpPartialEqSecurityMode
      mode .AesCcm128 = ok (!modeTen mode) := by
  cases mode <;> simp [SecurityMode.Insts.CoreCmpPartialEqSecurityMode.eq, SecurityMode.read_discriminant,
    modeTen, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]

def extensionWidth (bits : U16) : Usize :=
  if bits.val &&& 64 = 0 then 2#usize else 3#usize

theorem extension_width_exact (bits : U16) :
    proof_extension_len bits = ok (extensionWidth bits) := by
  simp [proof_extension_len, extensionWidth, lift]
  split <;> simp_all

def encryptedWidth (configuration : ConfigurationField) (payload : Nat) : Nat :=
  if configuration.raw.val % 256 = 255 then payload else configuration.raw.val % 256

theorem encrypted_width_exact (configuration : ConfigurationField) (payload : Usize) :
    proof_encrypted_len configuration payload ⦃ width =>
      width.val = encryptedWidth configuration payload.val ⦄ := by
  unfold proof_encrypted_len ConfigurationField.mode_specific_lower
  simp only [lift, bind_ok]
  generalize mask : UScalar.cast .U8 (configuration.raw &&& 255#u16) = low
  have lowValue : low.val = configuration.raw.val % 256 := by
    rw [← mask]
    simp [UScalar.cast_val_eq, Nat.and_two_pow_sub_one_eq_mod (n := 8)]
  split
  · have full : configuration.raw.val % 256 = 255 := lowValue.symm
    simp [encryptedWidth, full, spec_ok]
  · rename_i different
    have excludes : low.val ≠ 255 := fun same => different (UScalar.eq_of_val_eq same)
    simp [encryptedWidth, ← lowValue, excludes, spec_ok, core.convert.num.FromUsizeU8.from_val_eq]

#print axioms encrypted_width_exact

private def take (bytes : Slice U8) (length : Usize) : Slice U8 :=
  Slice.from (bytes.val.take length.val) (by simp)

private def finishPlan (payload : Mode10Payload) (extension : Usize) (counter : Array U8 4#usize)
    (remaining : Slice U8) : Result Plan := do
  match Usize.checked_sub remaining.len 8#usize with
  | none => ok (.Err .InvalidDataLength)
  | some width =>
    let data := take remaining width
    let tag := remaining.drop width
    let amount ← proof_encrypted_len payload.configuration width
    if amount.val ≤ width.val ∧ width.val - amount.val ≤ 255 ∧ amount.val ≤ 65535 ∧
      payload.context.identification_number.val ≤ 99999999 then
      ok (.Ok ⟨take payload.data extension, counter, data, tag, data.drop amount,
        extension, width, amount⟩)
    else ok (.Err .InvalidDataLength)

private def parseSegments (payload : Mode10Payload) (extension : Usize) : Result Plan :=
  match (payload.data.drop extension).val with
  | a :: b :: c :: d :: _ =>
    finishPlan payload extension (Array.make 4#usize [a,b,c,d]) ((payload.data.drop extension).drop 4#usize)
  | _ => ok (.Err .InvalidDataLength)

def expected (payload : Mode10Payload) : Result Plan := do
  if !modeTen payload.context.security_mode then ok (.Err (.UnsupportedMode payload.context.security_mode))
  else
    let mode ← payload.configuration.security_mode
    if !modeTen mode || payload.configuration.raw.val &&& 8192 = 0 then
      ok (.Err .UnsupportedConfiguration)
    else
      match payload.data.val with
      | low :: high :: _ =>
        let bits := core.num.U16.from_le_bytes (Array.make 2#usize [low, high])
        if bits.val &&& 49280 ≠ 0 || bits.val &&& 816 ≠ 272 then
          ok (.Err .UnsupportedConfiguration)
        else parseSegments payload (extensionWidth bits)
      | _ => ok (.Err .InvalidDataLength)

set_option linter.unusedSimpArgs false in
theorem segment_exact (payload : Mode10Payload) (n : Usize) :
    payload.proof_segments n = parseSegments payload n := by
  unfold Mode10Payload.proof_segments parseSegments
  by_cases fits : n.val ≤ payload.data.val.length
  · have cut : core.slice.Slice.split_at payload.data n =
        ok (take payload.data n, payload.data.drop n) := by
      simp [core.slice.Slice.split_at, List.splitAt_eq, fits, take]
      apply Slice.ext
      rfl
    simp only [UScalar.lt_equiv, Slice.len_val, Nat.not_lt_of_ge fits, ↓reduceIte, cut, bind_ok]
    rcases suffix : (payload.data.drop n).val with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, remain⟩⟩⟩⟩
    all_goals
      simp [suffix, Slice.len, Slice.index_usize, Slice.length,
        core.slice.index.SliceIndexRangeFromUsizeSlice.index]
    unfold finishPlan
    have four : ¬ remain.length + 1 + 1 + 1 + 1 < 4 := by omega
    simp [lift, Slice.len, suffix, four]
    have bound : remain.length < 2 ^ UScalarTy.Usize.numBits := by
      let available := ((payload.data.drop n).drop 4#usize).len
      have availableValue : available.val = remain.length := by simp [available, suffix]
      rw [← availableValue]
      exact available.hBounds
    have difference := Usize.checked_sub_bv_spec (Usize.ofNatCore remain.length bound) 8#usize
    cases lengthOption : Usize.checked_sub (Usize.ofNatCore remain.length bound) 8#usize with
    | none => simp [lengthOption]
    | some width =>
      simp [lengthOption] at difference
      simp only [lengthOption]
      have widthFits : width.val ≤ remain.length := by omega
      have tagSlice : Slice.from (remain.drop width.val) (by
          have bound := Slice.length_ineq ((payload.data.drop n).drop 4#usize)
          simp [suffix] at bound
          simp; omega) = ((payload.data.drop n).drop 4#usize).drop width := by
        apply Slice.ext
        simp [suffix]
      simp [core.slice.Slice.split_at, List.splitAt_eq, widthFits, tagSlice, take, suffix,
        Nat.min_eq_left widthFits]
      congr 1
      funext amount
      by_cases amountFits : amount.val ≤ width.val
      · simp [amountFits, Nat.not_lt_of_ge amountFits, Nat.min_eq_left amountFits,
          core.slice.Slice.split_at, List.splitAt_eq, Slice.length]
        have maxWord : U16.rMax = 65535 := rfl
        simp only [maxWord]
        simp only [Nat.min_eq_left widthFits, Nat.min_eq_left amountFits]
        by_cases clear : width.val ≤ 255 + amount.val
        · have clearGuard : ¬255 < width.val - amount.val := by omega
          by_cases encrypted : amount.val ≤ 65535
          · by_cases identity : payload.context.identification_number.val ≤ 99999999
            · simp [clear, encrypted, identity, clearGuard, Nat.not_lt_of_ge identity, Slice.drop]
            · simp [clear, encrypted, identity, clearGuard, Nat.lt_of_not_ge identity]
          · simp [clear, encrypted, clearGuard, Nat.lt_of_not_ge encrypted]
            omega
        · have clearGuard : 255 < width.val - amount.val := by omega
          simp [clear, clearGuard]
      · simp [amountFits, Nat.lt_of_not_ge amountFits]
  · have empty : (payload.data.drop n).val = [] := by
      simp [List.drop_eq_nil_of_le (Nat.le_of_lt (Nat.lt_of_not_ge fits))]
    simp [UScalar.lt_equiv, Nat.lt_of_not_ge fits, empty]

set_option linter.unusedSimpArgs false in
theorem exact (payload : Mode10Payload) : payload.proof_prepare = expected payload := by
  unfold Mode10Payload.proof_prepare expected
  simp [is_mode_ten]
  cases modeTen payload.context.security_mode <;> simp
  congr 1
  funext mode
  simp [is_mode_ten, ConfigurationField.impl.raw, lift]
  cases modeTen mode <;> simp
  by_cases config : payload.configuration.raw.val &&& 8192 = 0 <;> simp [config]
  rcases wire : payload.data.val with _ | ⟨low, _ | ⟨high, rest⟩⟩
  all_goals
    simp [wire, Slice.len, Slice.length, Slice.index_usize, lift, extension_width_exact, segment_exact]
  split_ifs <;> simp_all

#print axioms exact


theorem setup_bounds (payload : Mode10Payload) (plan : ProofMode10)
    (accepted : expected payload = ok (.Ok plan)) :
    plan.authenticated_extension.val.length = plan.extension_len.val ∧
    plan.extension_len.val ≤ 3 ∧ plan.cleartext.val.length ≤ 255 ∧ plan.tag.val.length = 8 := by
  unfold expected at accepted
  split at accepted <;> simp_all
  generalize cfg : payload.configuration.security_mode = mode at accepted
  cases mode using Result.cases <;> simp_all
  split at accepted <;> simp_all
  split at accepted <;> try simp_all
  split at accepted <;> simp_all
  unfold parseSegments at accepted
  split at accepted <;> simp_all
  unfold finishPlan at accepted
  split at accepted <;> simp_all
  rename_i low high tail wire mask raw a b c d remaining rest segment width width_eq
  let ext := extensionWidth (core.num.U16.from_le_bytes (Array.make 2#usize [low, high]))
  have width_spec := Usize.checked_sub_bv_spec ((payload.data.drop ext).drop 4#usize).len 8#usize
  dsimp [ext] at width_spec
  rw [width_eq] at width_spec
  have available : (extensionWidth (core.num.U16.from_le_bytes (Array.make 2#usize [low, high]))).val ≤ payload.data.val.length := by
    have h := congrArg List.length rest
    rw [wire]
    simp at h ⊢
    omega
  generalize amount_eq : proof_encrypted_len payload.configuration width = amount at accepted
  cases amount using Result.cases <;> simp [bind_ok] at accepted
  split at accepted <;> simp_all [take, extensionWidth]
  subst plan
  simp [Nat.min_eq_left available]
  split <;> simp_all
  all_goals (cases tail <;> simp_all; omega)

#print axioms setup_bounds

end Mode10Preflight
