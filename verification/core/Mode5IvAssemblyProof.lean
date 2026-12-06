import Mode5Iv

open Aeneas Aeneas.Std Result WP m_bus_core

namespace Mode5Iv

private theorem layout (manufacturer digits : List U8) (version device access : U8)
    (hm : manufacturer.length = 2) (hd : digits.length = 4) :
    (((((List.replicate 16 (0#u8)).setSlice! 0 manufacturer).setSlice! 2 digits).set 6 version).set 7 device).setSlice! 8
      (List.replicate 8 access) = manufacturer ++ digits ++ [version, device] ++ List.replicate 8 access := by
  rcases manufacturer with _ | ⟨m0, _ | ⟨m1, _ | ⟨_, _⟩⟩⟩ <;> simp at hm
  rcases digits with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at hd
  rfl

set_option maxHeartbeats 1000000 in
theorem assembled (payload : decryption.EncryptedPayload) (manufacturer : U16)
    (digits : Aeneas.Std.Array U8 4#usize) (device : U8)
    (mfr : ManufacturerCode.to_id payload.context.manufacturer = ok manufacturer)
    (number : decryption.decimal_to_bcd payload.context.identification_number = ok digits)
    (medium : U8.Insts.CoreConvertFromDeviceType.from payload.context.device_type = ok device) :
    payload._derive_iv ⦃ iv => iv.val =
      (core.num.U16.to_le_bytes manufacturer).val ++ digits.val ++
      [payload.context.version, device] ++ List.replicate 8 payload.context.access_number ⦄ := by
  unfold decryption.EncryptedPayload._derive_iv
  simp only [mfr, number, core.convert.IntoFrom.into, medium, bind_ok, lift]
  repeat' step
  rw [s6_post2, s7_post1, s6_post1, iv4_post, iv3_post]
  simp only [Array.set_val_eq, s3_post2, s_post2, s5_post, s2_post, Array.val_to_slice]
  exact layout _ _ _ _ _ (core.num.U16.to_le_bytes manufacturer).property digits.property

#print axioms assembled

end Mode5Iv
