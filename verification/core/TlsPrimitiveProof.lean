import ProductionTlsEffect

open Aeneas Aeneas.Std Result WP m_bus_core.decryption.mode13

namespace TlsPrimitive

abbrev Out := core.result.Result Unit Mode13Error × Slice U8

def nonceBytes (body : List U8) (session : TlsSession) : List U8 :=
  session.fixed_iv.val ++ body.take 8

def aadBytes (count : Usize) (sequence : U64) : List U8 :=
  (core.num.U64.to_be_bytes sequence).val ++ [23#u8, 3#u8, 3#u8] ++
    (core.num.U16.to_be_bytes (UScalar.cast .U16 count)).val

def ciphertextBytes (body : List U8) : List U8 :=
  (body.drop 8).take (body.length - 24)

def tagBytes (body : List U8) : List U8 :=
  (body.drop 8).drop (body.length - 24)

set_option linter.unusedSimpArgs false in
theorem framing (record : TlsRecord) (session : TlsSession) (sequence : U64)
    (output : Slice U8) (fits : 24 ≤ record.payload.val.length)
    (aesGcmOpen : TlsSession → List U8 → List U8 → List U8 → List U8 → Result Out)
    (cipher_contract : ∀ s nonce aad tag dest,
      proof_open_aes_gcm s nonce aad tag dest =
        aesGcmOpen s nonce.val aad.val tag.val dest.val) :
    decrypt_record record session sequence output =
      if output.val.length = record.payload.val.length - 24 then
        aesGcmOpen session (nonceBytes record.payload.val session)
          (aadBytes (Slice.from (ciphertextBytes record.payload.val) (by
            have bound := Slice.length_ineq record.payload
            simp [ciphertextBytes]; omega)).len sequence)
          (tagBytes record.payload.val) (ciphertextBytes record.payload.val)
      else fail .panic := by
  have eight : 8 ≤ record.payload.val.length := by omega
  unfold decrypt_record
  simp [core.slice.Slice.split_at, eight]
  have drop_bound : (record.payload.val.drop 8).length ≤ Usize.max := by
    have := Slice.length_ineq record.payload
    simp; omega
  have subtract : (Slice.from (record.payload.val.drop 8) drop_bound).len - 16#usize
    ⦃ n => n.val = record.payload.val.length - 24 ⦄ := by
    step as ⟨n, post⟩; simp [Slice.len] at *; omega
  cases arithmetic : (Slice.from (record.payload.val.drop 8) drop_bound).len - 16#usize using Result.cases
  · rename_i width
    rw [arithmetic, spec_ok] at subtract
    have width_ok : width.val ≤ record.payload.val.length - 8 := by omega
    have second : record.payload.val.length ≤ record.payload.val.length - 8 + 24 := by omega
    have fixed_all : session.fixed_iv.val.take 4 = session.fixed_iv.val := List.take_of_length_le (by simp)
    have seq_all : (core.num.U64.to_be_bytes sequence).val.take 8 =
        (core.num.U64.to_be_bytes sequence).val := List.take_of_length_le (by simp)
    have cipher_all (size : U16) : (core.num.U16.to_be_bytes size).val.take 2 =
        (core.num.U16.to_be_bytes size).val := List.take_of_length_le (by simp)
    have tagWidth : record.payload.val.length - (8 + (record.payload.val.length - 24)) = 16 := by omega
    have tagSize (valid : 16 < 2 ^ UScalarTy.Usize.numBits) : Usize.ofNatCore 16 valid = 16#usize := rfl
    by_cases capacity : output.val.length = record.payload.val.length - 24 <;>
      simp [arithmetic, subtract, width_ok, eight, second, fixed_all, seq_all, cipher_all, capacity, tagWidth, tagSize,
      core.array.TryFromSharedArraySlice.try_from, core.slice.Slice.split_at, List.splitAt_eq,
      core.array.Array.index_mut, core.ops.index.IndexMutSlice, lift,
      core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut,
      core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
      core.slice.Slice.copy_from_slice, Slice.len, Slice.length, Array.to_slice, Array.from_slice,
      Slice.drop, List.slice, List.setSlice!, List.take_take, List.take_append, List.drop_append, nonceBytes, aadBytes, ciphertextBytes, tagBytes, cipher_contract]
  · simp [arithmetic] at subtract
  · simp [arithmetic] at subtract

abbrev AesGcmOpen :=
  TlsSession → List U8 → List U8 → List U8 → List U8 → Result Out

def expected (aesGcmOpen : AesGcmOpen) (body : List U8) (session : TlsSession)
    (sequence : U64) (output : Slice U8) : Result Out :=
  if body.length < 8 then fail .panic
  else if body.length < 24 then fail .integerOverflow
  else if output.val.length = body.length - 24 then
    if bounded : body.length ≤ Usize.max then
      aesGcmOpen session (nonceBytes body session)
        (aadBytes (Slice.from (ciphertextBytes body) (by simp [ciphertextBytes]; omega)).len sequence)
        (tagBytes body) (ciphertextBytes body)
    else fail .panic
  else fail .panic

set_option linter.unusedSimpArgs false in
theorem exact (aesGcmOpen : AesGcmOpen)
    (cipher_contract : ∀ s nonce aad tag dest,
      proof_open_aes_gcm s nonce aad tag dest =
        aesGcmOpen s nonce.val aad.val tag.val dest.val)
    (record : TlsRecord) (session : TlsSession) (sequence : U64) (output : Slice U8) :
    decrypt_record record session sequence output =
      expected aesGcmOpen record.payload.val session sequence output := by
  by_cases fits : 24 ≤ record.payload.val.length
  · have eight : ¬ record.payload.val.length < 8 := by omega
    rw [framing record session sequence output fits aesGcmOpen cipher_contract]
    simp [expected, fits, eight, Slice.length_ineq]
  · by_cases eight : 8 ≤ record.payload.val.length
    · have length : record.payload.val.length - 8 < 16 := by omega
      have bounded : (record.payload.val.drop 8).length ≤ Usize.max := by
        have := Slice.length_ineq record.payload
        simp; omega
      have subtraction : (Slice.from (record.payload.val.drop 8) bounded).len - 16#usize =
          fail .integerOverflow := by
        change UScalar.sub _ _ = _
        unfold UScalar.sub
        have smaller : (Slice.from (record.payload.val.drop 8) bounded).len.val < (16#usize : Usize).val := by
          simpa using length
        simp only [smaller, ite_true]
      simp [decrypt_record, expected, fits, eight, Nat.not_lt_of_ge eight, core.slice.Slice.split_at,
        subtraction, Nat.lt_of_not_ge fits]
    · have short : record.payload.val.length < 8 := by omega
      simp [decrypt_record, expected, eight, short, core.slice.Slice.split_at]

#print axioms exact
#print axioms framing

end TlsPrimitive
