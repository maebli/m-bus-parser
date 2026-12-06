import ProductionDecryptProof
import ProductionMode5IvAssembly
import ProductionMode5Bcd
import ProductionCbcWorker

open Aeneas Aeneas.Std Result WP m_bus_core m_bus_core.decryption

namespace ProductionMode5Decrypt

def ivBytes (payload : EncryptedPayload) (manufacturer : U16)
    (digits : Array U8 4#usize) (device : U8) : List U8 :=
  (core.num.U16.to_le_bytes manufacturer).val ++ digits.val ++
    [payload.context.version, device] ++ List.replicate 8 payload.context.access_number

def ivExpected (payload : EncryptedPayload) : Result (Array U8 16#usize) := do
  let manufacturer ← ManufacturerCode.to_id payload.context.manufacturer
  let digits ← decimal_to_bcd payload.context.identification_number
  let device ← U8.Insts.CoreConvertFromDeviceType.from payload.context.device_type
  ok (Array.make 16#usize (ivBytes payload manufacturer digits device) (by simp [ivBytes]))

private theorem device_byte (device : DeviceType) :
    ∃ byte, U8.Insts.CoreConvertFromDeviceType.from device = ok byte := by
  cases device <;> solve | exact ⟨_, rfl⟩

private def Closed {α : Type} (result : Result α) : Prop :=
  (∃ value, result = ok value) ∨ ∃ error, result = fail error

private theorem closed_bind {α β : Type} (x : Result α) (k : α → Result β)
    (hx : Closed x) (hk : ∀ value, Closed (k value)) : Closed (Std.bind x k) := by
  rcases hx with ⟨value, rfl⟩ | ⟨error, rfl⟩
  · simpa only [bind_ok] using hk value
  · exact Or.inr ⟨error, by simp⟩

private theorem closed_ok {α : Type} (value : α) : Closed (ok value) := Or.inl ⟨value, rfl⟩

private theorem closed_try (value : Nat) : Closed (UScalar.tryMk .U16 value) := by
  unfold UScalar.tryMk
  cases UScalar.tryMkOpt .U16 value with
  | none => exact Or.inr ⟨_, rfl⟩
  | some x => exact closed_ok x

private theorem closed_sub (x y : U16) : Closed (x - y) := by
  change Closed (UScalar.sub x y)
  unfold UScalar.sub
  split
  · exact Or.inr ⟨_, rfl⟩
  · exact closed_ok _

private theorem closed_array (xs : Array Char 3#usize) (i : Usize) :
    Closed (Array.index_usize xs i) := by
  unfold Array.index_usize
  split
  · exact Or.inr ⟨_, rfl⟩
  · exact closed_ok _

private theorem closed_manufacturer (manufacturer : ManufacturerCode) :
    Closed (ManufacturerCode.to_id manufacturer) := by
  unfold ManufacturerCode.to_id
  repeat' first
    | apply closed_bind
    | intro value
    | exact closed_array _ _
    | exact closed_sub _ _
    | exact closed_try _
    | exact closed_ok _

theorem iv_exact (payload : EncryptedPayload) : payload._derive_iv = ivExpected payload := by
  rcases closed_manufacturer payload.context.manufacturer with ⟨manufacturer, manufacturer_eq⟩ | ⟨error, manufacturer_eq⟩
  · obtain ⟨digits, digits_eq, _⟩ := DecimalBcd.decimal_to_bcd_value payload.context.identification_number
    obtain ⟨device, device_eq⟩ := device_byte payload.context.device_type
    have assembled := Mode5Iv.assembled payload manufacturer digits device manufacturer_eq digits_eq device_eq
    cases iv_eq : payload._derive_iv using Result.cases
    · rename_i iv
      rw [iv_eq, spec_ok] at assembled
      simp only [ivExpected, manufacturer_eq, digits_eq, device_eq, bind_ok]
      congr 1
      apply Aeneas.Std.Array.ext
      simpa [ivBytes] using assembled
    · simp [iv_eq] at assembled
    · simp [iv_eq] at assembled
  · simp [EncryptedPayload._derive_iv, ivExpected, manufacturer_eq]

theorem public_exact {K : Type} (keys : KeyProvider K) (provider : K)
    (payload : EncryptedPayload) (output : Slice U8) :
    payload.decrypt_into keys provider output =
      ProductionDecrypt.expected keys provider ivExpected (AesCbcWorker.expected proof_aes_cbc_blocks)
        payload output :=
  ProductionDecrypt.public_exact keys provider _ _ (funext iv_exact) (AesCbcWorker.exact _ rfl) payload output

theorem selected {K : Type} (keys : KeyProvider K) (provider : K)
    (payload : EncryptedPayload) (output key : Slice U8) (manufacturer : U16)
    (mode : payload.context.security_mode = .AesCbc128IvNonZero)
    (key_eq : keys.get_key provider payload.context = ok (.Ok key))
    (manufacturer_eq : ManufacturerCode.to_id payload.context.manufacturer = ok manufacturer) :
    ∃ device : U8, ∃ vector : Array U8 16#usize,
      U8.Insts.CoreConvertFromDeviceType.from payload.context.device_type = ok device ∧
      vector.val.map (fun byte => byte.val) =
        (core.num.U16.to_le_bytes manufacturer).val.map (fun byte => byte.val) ++
        DecimalBcd.packedBytes 4 payload.context.identification_number.val ++
        [payload.context.version.val, device.val] ++ List.replicate 8 payload.context.access_number.val ∧
      payload.decrypt_into keys provider output =
        AesCbcWorker.expected proof_aes_cbc_blocks payload.data key vector.to_slice output := by
  obtain ⟨digits, digits_eq, packed⟩ := DecimalBcd.decimal_to_bcd_value payload.context.identification_number
  obtain ⟨device, device_eq⟩ := device_byte payload.context.device_type
  let vector := Array.make 16#usize (ivBytes payload manufacturer digits device) (by simp [ivBytes])
  refine ⟨device, vector, device_eq, ?_, ?_⟩
  · simp [vector, ivBytes, packed]
  · rw [public_exact keys provider]
    simp [ProductionDecrypt.expected, key_eq, mode, ivExpected, manufacturer_eq, digits_eq,
      device_eq, vector, bind_ok]

#print axioms selected
#print axioms iv_exact
#print axioms public_exact

end ProductionMode5Decrypt
