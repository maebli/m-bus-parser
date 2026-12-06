import ProductionShortTplDecrypt

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.m_bus_core
open m_bus_application_layer.m_bus_core.decryption

namespace ShortTplMode5

abbrev Outcome := core.result.Result Usize DecryptionError × Slice U8

def encryptedWidth (header : ShortTplHeader) (data : Slice U8) : Result Usize := do
  let lower ← header.configuration_field.mode_specific_lower
  let blocks ← lower >>> 4#i32
  if blocks = 15#u8 then ok data.len
  else core.convert.num.FromUsizeU8.from blocks * 16#usize

def slicePrefix (data : Slice U8) (width : Nat) : Slice U8 :=
  Slice.from (data.val.take width) (by simp)

def callbackResult (data target : Slice U8) (width : Usize)
    (returned : core.result.Result Usize DecryptionError × Slice U8)
    (output : Slice U8) : Outcome :=
  let (result, changed) := returned
  let tail := match result with
    | .Ok _ => data.val.drop width.val
    | .Err _ => target.val.drop width.val
  let rewritten :=
    if changed.val.length = width.val then changed.val ++ tail
    else target.val
  let newOutput := Slice.from (output.val.setSlice! 0 rewritten) (by simp)
  let returnedResult := match result with
    | .Ok _ => .Ok data.len
    | .Err error => .Err error
  (returnedResult, newOutput)

noncomputable def expected {K : Type} (keys : KeyProvider K) (header : ShortTplHeader)
    (data : Slice U8) (context : KeyContext) (provider : K) (output : Slice U8) : Result Outcome := do
  let lower ← header.configuration_field.mode_specific_lower
  let blocks ← lower >>> 4#i32
  let width ← if blocks = 15#u8 then ok data.len
    else core.convert.num.FromUsizeU8.from blocks * 16#usize
  let fraction ← width % 16#usize
  if fraction ≠ 0#usize ∨ width.val > data.val.length ∨ data.val.length > output.val.length then
    ok (.Err .InvalidDataLength, output)
  else
    let target := slicePrefix output data.val.length
    let returned ← EncryptedPayload.decrypt_into keys
      ⟨slicePrefix data width.val, context⟩ provider (slicePrefix target width.val)
    ok (callbackResult data target width returned output)

set_option linter.unusedSimpArgs false in
theorem exact {K : Type} (keys : KeyProvider K) (header : ShortTplHeader)
    (data : Slice U8) (context : KeyContext) (provider : K) (output : Slice U8) :
    header.proof_decrypt_mode5 keys data context provider output =
      expected keys header data context provider output := by
  unfold ShortTplHeader.proof_decrypt_mode5 expected
  simp only [bind_assoc, lift, bind_ok]
  congr 1
  funext lower
  congr 1
  funext blocks
  congr 1
  funext width
  congr 1
  funext fraction
  have dataWidth : data.len.val = data.val.length := by simp
  by_cases rem : fraction = 0#usize
  · by_cases inputFit : width.val ≤ data.val.length
    · by_cases outputFit : data.val.length ≤ output.val.length
      · have targetFit : width.val ≤ min data.val.length output.val.length := by omega
        simp [rem, inputFit, outputFit, Nat.not_lt_of_ge inputFit, Nat.not_lt_of_ge outputFit, dataWidth, targetFit, core.slice.Slice.split_at,
          core.slice.Slice.split_at_mut, core.slice.Slice.get_mut,
          core.slice.index.SliceIndexRangeToUsizeSlice.get_mut, EncryptedPayload.new,
          slicePrefix, List.slice, Nat.min_eq_left outputFit]
        congr 1
        funext returned
        obtain ⟨result, changed⟩ := returned
        cases result <;>
          simp [callbackResult, rem, inputFit, outputFit, slicePrefix, core.slice.Slice.copy_from_slice,
            Nat.min_eq_left outputFit, Nat.min_eq_left inputFit]
        all_goals
          split_ifs <;> simp_all [Slice.length, Nat.min_eq_left outputFit]
      · simp [rem, inputFit, outputFit, Nat.not_lt_of_ge inputFit, Nat.lt_of_not_ge outputFit, dataWidth, core.slice.Slice.split_at,
          core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice.get_mut]
    · simp [rem, inputFit, Nat.lt_of_not_ge inputFit, dataWidth]
  · simp [rem]

def encryptedBytes (header : ShortTplHeader) (data : List U8) : Nat :=
  let blocks := header.configuration_field.raw.val / 16 % 16
  if blocks = 15 then data.length else blocks * 16

theorem width_exact (header : ShortTplHeader) (data : Slice U8) :
    encryptedWidth header data ⦃ width => width.val = encryptedBytes header data.val ⦄ := by
  unfold encryptedWidth ConfigurationField.mode_specific_lower
  simp only [lift, bind_ok]
  step as ⟨blocks, blocksValue⟩
  have lowerBound : header.configuration_field.raw.val % 256 < 256 := Nat.mod_lt _ (by decide)
  have bits : blocks.val = header.configuration_field.raw.val / 16 % 16 := by
    simp [blocksValue, UScalar.cast_val_eq, Nat.and_two_pow_sub_one_eq_mod (n := 8),
      Nat.shiftRight_eq_div_pow]
    omega
  have size : blocks.val ≤ 15 := by omega
  by_cases full : blocks = 15#u8
  · simp [full, ← bits, encryptedBytes, spec_ok]
  · simp only [full, ↓reduceIte]
    step as ⟨width, widthValue⟩
    have notFull : blocks.val ≠ 15 := by
      intro value
      apply full
      apply UScalar.eq_of_val_eq
      simpa using value
    simp [encryptedBytes, ← bits, notFull, widthValue]


#print axioms width_exact
#print axioms exact

end ShortTplMode5
