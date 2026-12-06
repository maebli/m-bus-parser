import ProductionWiredMode5Proof
import WiredMode5IvAssembly
import WiredModeBcd
import WireManufacturerEncodeOnWired

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_core m_bus_core.decryption

namespace ProductionWiredMode5Iv

theorem exact_vector (payload : EncryptedPayload) (manufacturer : U16)
    (manufacturer_ok : ManufacturerCode.to_id payload.context.manufacturer = ok manufacturer) :
    ∃ (device : U8) (vector : Aeneas.Std.Array U8 16#usize), U8.Insts.CoreConvertFromDeviceType.from payload.context.device_type = ok device ∧
      payload._derive_iv = ok vector ∧
      vector.val.map (fun byte => byte.val) =
        (core.num.U16.to_le_bytes manufacturer).val.map (fun byte => byte.val) ++
        DecimalBcd.packedBytes 4 payload.context.identification_number.val ++
        [payload.context.version.val, device.val] ++ List.replicate 8 payload.context.access_number.val := by
  obtain ⟨digits, packed, wireDigits⟩ := DecimalBcd.decimal_to_bcd_value payload.context.identification_number
  have medium : ∃ device, U8.Insts.CoreConvertFromDeviceType.from payload.context.device_type = ok device := by
    cases payload.context.device_type <;> exact ⟨_, rfl⟩
  obtain ⟨device, device_eq⟩ := medium
  have checked := Mode5Iv.assembled payload manufacturer digits device manufacturer_ok packed device_eq
  cases ran : payload._derive_iv using Result.cases with
  | div => simp [ran] at checked
  | vis event resume => simp [ran] at checked
  | ret vector =>
    rw [ran, spec_ok] at checked
    exact ⟨device, vector, device_eq, rfl, by simp [checked, wireDigits]⟩

theorem cbc_call {K : Type} (keys : KeyProvider K) (payload : EncryptedPayload)
    (provider : K) (output key : Slice U8) (manufacturer : U16)
    (selected : payload.context.security_mode = .AesCbc128IvNonZero)
    (lookup : keys.get_key provider payload.context = ok (.Ok key))
    (manufacturer_ok : ManufacturerCode.to_id payload.context.manufacturer = ok manufacturer) :
    ∃ (device : U8) (vector : Aeneas.Std.Array U8 16#usize), U8.Insts.CoreConvertFromDeviceType.from payload.context.device_type = ok device ∧
      vector.val.map (fun byte => byte.val) =
        (core.num.U16.to_le_bytes manufacturer).val.map (fun byte => byte.val) ++
        DecimalBcd.packedBytes 4 payload.context.identification_number.val ++
        [payload.context.version.val, device.val] ++ List.replicate 8 payload.context.access_number.val ∧
      payload.decrypt_into keys provider output =
        AesCbcWorker.expected proof_aes_cbc_blocks payload.data key vector.to_slice output := by
  obtain ⟨device, vector, device_eq, ran, bytes⟩ := exact_vector payload manufacturer manufacturer_ok
  refine ⟨device, vector, device_eq, bytes, ?_⟩
  rw [ProductionDecrypt.public_exact keys provider _ _ rfl (AesCbcWorker.exact _ rfl)]
  simp [ProductionDecrypt.expected, lookup, selected, ran, bind_ok]

theorem finish_with_vector {K : Type} (keys : KeyProvider K) (context : KeyContext)
    (provider : K) (data output key : Slice U8) (width : Usize) (manufacturer : U16)
    (selected : context.security_mode = .AesCbc128IvNonZero)
    (lookup : keys.get_key provider context = ok (.Ok key))
    (manufacturer_ok : ManufacturerCode.to_id context.manufacturer = ok manufacturer)
    (alignment : width.val % 16 = 0) (inputFits : width.val ≤ data.val.length)
    (outputFits : data.val.length ≤ output.val.length) :
    ∃ (device : U8) (vector : Aeneas.Std.Array U8 16#usize), U8.Insts.CoreConvertFromDeviceType.from context.device_type = ok device ∧
      vector.val.map (fun byte => byte.val) =
        (core.num.U16.to_le_bytes manufacturer).val.map (fun byte => byte.val) ++
        DecimalBcd.packedBytes 4 context.identification_number.val ++
        [context.version.val, device.val] ++ List.replicate 8 context.access_number.val ∧
      ProductionWiredMode5.finish keys data output context provider width =
        (do
          let target := ShortTplMode5.slicePrefix output data.val.length
          let result ← AesCbcWorker.expected proof_aes_cbc_blocks
            (ShortTplMode5.slicePrefix data width.val) key vector.to_slice
            (ShortTplMode5.slicePrefix target width.val)
          ok (ShortTplMode5.callbackResult data target width result output)) := by
  let input : EncryptedPayload := ⟨ShortTplMode5.slicePrefix data width.val, context⟩
  obtain ⟨device, vector, device_eq, iv, bytes⟩ := exact_vector input manufacturer manufacturer_ok
  refine ⟨device, vector, device_eq, bytes, ?_⟩
  simp [ProductionWiredMode5.finish, alignment, Nat.not_lt_of_ge inputFits,
    Nat.not_lt_of_ge outputFits, ProductionDecrypt.expected, lookup, selected,
    show (EncryptedPayload.mk (ShortTplMode5.slicePrefix data width.val) context)._derive_iv =
      ok vector from iv, bind_ok]

theorem finish_with_wire_vector {K : Type} (keys : KeyProvider K) (context : KeyContext)
    (provider : K) (data output key : Slice U8) (width : Usize) (wireManufacturer : U16)
    (selected : context.security_mode = .AesCbc128IvNonZero)
    (lookup : keys.get_key provider context = ok (.Ok key))
    (decoded : ProductionManufacturerCode.agrees wireManufacturer (.Ok context.manufacturer))
    (alignment : width.val % 16 = 0) (inputFits : width.val ≤ data.val.length)
    (outputFits : data.val.length ≤ output.val.length) :
    ∃ (manufacturer : U16) (device : U8) (vector : Aeneas.Std.Array U8 16#usize),
      manufacturer.val = wireManufacturer.val % 32768 ∧
      U8.Insts.CoreConvertFromDeviceType.from context.device_type = ok device ∧
      vector.val.map (fun byte => byte.val) =
        (core.num.U16.to_le_bytes manufacturer).val.map (fun byte => byte.val) ++
        DecimalBcd.packedBytes 4 context.identification_number.val ++
        [context.version.val, device.val] ++ List.replicate 8 context.access_number.val ∧
      ProductionWiredMode5.finish keys data output context provider width =
        (do
          let target := ShortTplMode5.slicePrefix output data.val.length
          let result ← AesCbcWorker.expected proof_aes_cbc_blocks
            (ShortTplMode5.slicePrefix data width.val) key vector.to_slice
            (ShortTplMode5.slicePrefix target width.val)
          ok (ShortTplMode5.callbackResult data target width result output)) := by
  obtain ⟨manufacturer, encoded, exactWord⟩ :=
    WireManufacturerEncode.decoded_roundtrip wireManufacturer context.manufacturer decoded
  obtain ⟨device, vector, medium, bytes, decrypt⟩ :=
    finish_with_vector keys context provider data output key width manufacturer selected lookup encoded
      alignment inputFits outputFits
  exact ⟨manufacturer, device, vector, exactWord, medium, bytes, decrypt⟩

#print axioms finish_with_wire_vector
#print axioms finish_with_vector
#print axioms exact_vector
#print axioms cbc_call

end ProductionWiredMode5Iv
