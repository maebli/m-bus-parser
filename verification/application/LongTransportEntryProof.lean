import LongTransportProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.m_bus_core

namespace OmsLongTransport

def LegacyControl.byte : LegacyControl → U8
  | .response false => 0x72#u8
  | .response true => 0x76#u8
  | .send => 0x5B#u8

private theorem control_decode (ci : LegacyControl) :
    ControlInformation.from ci.byte = ok (.Ok ci.controlInformation) := by
  rcases ci with ⟨_ | _⟩ | _ <;> try rfl
  all_goals
    change (do
      let i ← ok (_ : U8)
      ok (core.result.Result.Ok (ControlInformation.ResponseWithVariableDataStructure (i != 0#u8)))) = _
    simp only [bind_tc_ok]
    rfl

theorem long_dispatch (input : Slice U8) (ci : LegacyControl) (payload : List U8) (strict : Bool)
    (wire : input.val = ci.byte :: payload) :
    UserDataBlock.parse input strict = parse_long_user_data ci.controlInformation ci.byte input := by
  have direct : ci.byte ≠ 0x90#u8 := by rcases ci with ⟨_ | _⟩ | _ <;> decide
  simp only [UserDataBlock.parse, core.slice.Slice.is_empty, Slice.index_usize]
  simp [wire, direct, control_decode, core.result.Result.Insts.CoreOpsTry.branch]
  rcases ci with ⟨_ | _⟩ | _ <;> rfl

#print axioms long_dispatch

theorem complete_header_accepted (input : Slice U8) (ci : LegacyControl) (strict : Bool)
    (id0 id1 id2 id3 m0 m1 version device access status low high : U8) (payload : List U8)
    (number : Nat)
    (wire : input.val =
      ci.byte :: id0 :: id1 :: id2 :: id3 :: m0 :: m1 :: version :: device :: access :: status ::
        low :: high :: payload)
    (valid : MeterIdentification.decimalValue 0 (identificationBytes ci id0 id1 id2 id3).val.reverse =
      .ok number) :
    ∃ header : LongTplHeader,
      UserDataBlock.parse input strict = ok (.Ok (.VariableDataStructureWithLongTplHeader
        none none header (input.drop 13#usize))) ∧
      header.identification_number.number.val = number ∧
      PackedManufacturer.hasCode (core.num.U16.from_le_bytes (Array.make 2#usize [m0, m1]))
        header.manufacturer ∧
      header.version = version ∧ DeviceType.Insts.CoreConvertFromU8.from device = ok header.device_type ∧
      header.short_tpl_header.control_information = ci.byte ∧ header.short_tpl_header.access_number = access ∧
      header.short_tpl_header.status = status ∧
      header.short_tpl_header.configuration_field.raw.val = low.val + 256 * high.val ∧
      header.lsb_order = ci.order := by
  rw [long_dispatch input ci _ strict wire, complete_header input ci ci.byte _ _ _ _ _ _ _ _ _ _ _ _ _ _ wire]
  have value {α : Type} {computation : Result α} {post : α → Prop}
      (checked : computation ⦃ post ⦄) : ∃ result, computation = ok result ∧ post result := by
    cases h : computation <;> simp_all
  obtain ⟨id, idReturns, agrees⟩ := value
    (MeterIdentification.identification_correct (identificationBytes ci id0 id1 id2 id3))
  rw [valid] at agrees
  cases id with
  | Err error => cases error <;> simp [MeterIdentification.hasValue] at agrees
  | Ok id =>
    obtain ⟨manufacturer, manufacturerReturns, manufacturerCode⟩ := value
      (PackedManufacturer.from_id_correct (core.num.U16.from_le_bytes (Array.make 2#usize [m0, m1])))
    obtain ⟨medium, mediumReturns, _⟩ := value (wireless_device_total device)
    obtain ⟨flags, statusReturns, flagsEq⟩ := value (OmsShortTransport.status_preserved status)
    subst flags
    obtain ⟨word, wordReturns, wordValue⟩ := value (WireBytes.littleEndianWord low high)
    refine ⟨⟨⟨id⟩, manufacturer, version, medium, ⟨ci.byte, access, status, ⟨word⟩⟩, ci.order⟩, ?_,
      ?_, manufacturerCode, rfl, mediumReturns, rfl, rfl, rfl, wordValue, rfl⟩
    · simp [IdentificationNumber.from_bcd_hex_digits, idReturns, core.result.Result.Insts.CoreOpsTry.branch,
        manufacturerReturns, mediumReturns, parse_status_field, statusReturns, ConfigurationField.from_bytes,
        wordReturns]
    · simpa [MeterIdentification.hasValue, eq_comm] using agrees

#print axioms complete_header_accepted

end OmsLongTransport
