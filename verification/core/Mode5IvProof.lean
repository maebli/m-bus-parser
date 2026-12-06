import Mode5IvAssemblyProof
import DecimalBcdProof
import DeviceRoundTripProof
import Mode5IdentificationProof

open Aeneas Aeneas.Std Result WP m_bus_core

namespace Mode5Iv

theorem assembled_with_decimal (payload : decryption.EncryptedPayload) (manufacturer : U16)
    (device : U8)
    (mfr : ManufacturerCode.to_id payload.context.manufacturer = ok manufacturer)
    (decoded : DeviceType.Insts.CoreConvertFromU8.from device = ok payload.context.device_type) :
    payload._derive_iv ⦃ iv => iv.val.map (fun byte => byte.val) =
      (core.num.U16.to_le_bytes manufacturer).val.map (fun byte => byte.val) ++
      DecimalBcd.packedBytes 4 payload.context.identification_number.val ++
      [payload.context.version.val, device.val] ++ List.replicate 8 payload.context.access_number.val ⦄ := by
  obtain ⟨digits, bcd, encoded⟩ := DecimalBcd.decimal_to_bcd_value payload.context.identification_number
  have medium := DeviceCode.round_trip device
  rw [decoded, spec_ok] at medium
  apply spec_mono (assembled payload manufacturer digits device mfr bcd medium)
  intro iv fullLayout
  simp [fullLayout, encoded]

private theorem decimal_append (accumulator : Nat) (before suffix : List U8) :
    MeterIdentification.decimalValue accumulator (before ++ suffix) =
      (MeterIdentification.decimalValue accumulator before).bind
        (fun next => MeterIdentification.decimalValue next suffix) := by
  induction before generalizing accumulator with
  | nil => rfl
  | cons byte rest ih =>
    simp only [List.cons_append, MeterIdentification.decimalValue]
    split
    · exact ih _
    · rfl

private theorem decimal_byte_repacked (byte : U8) (remaining : Nat)
    (tens : byte.val / 16 ≤ 9) (units : byte.val % 16 ≤ 9) :
    DecimalBcd.digitPair (100 * remaining + 10 * (byte.val / 16) + byte.val % 16) = byte.val ∧
      (100 * remaining + 10 * (byte.val / 16) + byte.val % 16) / 100 = remaining := by
  unfold DecimalBcd.digitPair
  constructor <;> omega

private theorem repacked (bytes : List U8) (number : Nat)
    (decoded : MeterIdentification.decimalValue 0 bytes.reverse = .ok number) :
    DecimalBcd.packedBytes bytes.length number = bytes.map (fun byte => byte.val) := by
  induction bytes generalizing number with
  | nil => simp [DecimalBcd.packedBytes]
  | cons byte rest ih =>
    rw [List.reverse_cons, decimal_append] at decoded
    cases parsed : MeterIdentification.decimalValue 0 rest.reverse with
    | error partialValue =>
      rw [parsed] at decoded
      change (Except.error partialValue : Except Nat Nat) = .ok number at decoded
      contradiction
    | ok remaining =>
      rw [parsed] at decoded
      change MeterIdentification.decimalValue remaining [byte] = .ok number at decoded
      by_cases valid : byte.val / 16 ≤ 9 ∧ byte.val % 16 ≤ 9
      · simp [MeterIdentification.decimalValue, valid] at decoded
        subst number
        obtain ⟨octet, restNumber⟩ := decimal_byte_repacked byte remaining valid.1 valid.2
        simp [DecimalBcd.packedBytes, octet, restNumber, ih remaining parsed]
      · simp [MeterIdentification.decimalValue, valid] at decoded

theorem assembled_with_received_identification (payload : decryption.EncryptedPayload) (manufacturer : U16)
    (received : Aeneas.Std.Array U8 4#usize) (device : U8)
    (mfr : ManufacturerCode.to_id payload.context.manufacturer = ok manufacturer)
    (id : bcd_hex_digits_to_u32 received = ok (.Ok payload.context.identification_number))
    (decoded : DeviceType.Insts.CoreConvertFromU8.from device = ok payload.context.device_type) :
    payload._derive_iv ⦃ iv => iv.val =
      (core.num.U16.to_le_bytes manufacturer).val ++ received.val ++
      [payload.context.version, device] ++ List.replicate 8 payload.context.access_number ⦄ := by
  have receivedValue := MeterIdentification.identification_correct received
  rw [id, spec_ok] at receivedValue
  have encoded := repacked received.val payload.context.identification_number.val receivedValue
  rw [received.property] at encoded
  obtain ⟨digits, bcd, packed⟩ := DecimalBcd.decimal_to_bcd_value payload.context.identification_number
  have sameBytes : digits.val = received.val := by
    apply List.map_injective_iff.mpr (fun _ _ same => UScalar.eq_of_val_eq same)
    exact packed.trans encoded
  have medium := DeviceCode.round_trip device
  rw [decoded, spec_ok] at medium
  simpa only [sameBytes] using assembled payload manufacturer digits device mfr bcd medium

#print axioms assembled_with_received_identification

#print axioms assembled_with_decimal

end Mode5Iv
