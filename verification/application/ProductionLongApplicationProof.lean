import ProductionShortIteratorProof
import ProductionLongIdentification
import LongManufacturerOnWire
import ProductionLongDeviceTotal

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.m_bus_core
open ProductionShortApplication

namespace ProductionLongApplication

def idBytes (a b c d : U8) (reverse : Bool) : Array U8 4#usize :=
  if reverse then Array.make 4#usize [d, c, b, a] else Array.make 4#usize [a, b, c, d]

theorem id_order (a b c d : U8) (reverse : Bool) :
    UserDataBlock.proof_identification_order (Array.make 4#usize [a, b, c, d]) reverse =
      ok (idBytes a b c d reverse) := by
  cases reverse
  · rfl
  · simp [UserDataBlock.proof_identification_order, idBytes, Array.to_slice_mut, Array.to_slice,
      Array.from_slice, core.slice.Slice.reverse, Array.make, lift]

inductive Route : U8 → ControlInformation → Bool → Prop
  | send : Route 0x5B#u8 .DataSentWithLongTransportLayer false
  | little : Route 0x72#u8 (.ResponseWithVariableDataStructure false) false
  | big : Route 0x76#u8 (.ResponseWithVariableDataStructure true) true

set_option maxHeartbeats 2000000 in
private theorem dispatch (data : Slice U8) (strict : Bool) (ci : U8) (ctrl : ControlInformation)
    (reverse : Bool) (route : Route ci ctrl reverse) (tail : List U8) (wire : data.val = ci :: tail) :
    UserDataBlock.parse data strict = UserDataBlock.proof_dispatch_long data ctrl ci := by
  rw [ProductionPublicDispatch.exact]
  have classified : ProductionApplicationEntry.controlOutcome data ci = ok (.Ok ctrl) := by
    cases route <;> try rfl
    all_goals
      change (do
        let i ← ok (_ : U8)
        ok (core.result.Result.Ok (ControlInformation.ResponseWithVariableDataStructure (i != 0#u8)))) = _
      simp only [bind_tc_ok]
      rfl
  have ordinary : ci ≠ 0x90#u8 := by cases route <;> decide
  simp only [ProductionApplicationEntry.outcome, wire, List.head?_cons, ite_eq_right ordinary,
    classified, bind_ok]
  cases route <;> rfl

attribute [local simp] core.option.Option.ok_or core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame.from spec_ok

private def CheckedId (tail : List U8) (reverse : Bool) (error : ApplicationLayerError) : Prop :=
  match tail with
  | a :: b :: c :: d :: _ =>
    IdentificationNumber.from_bcd_hex_digits (idBytes a b c d reverse) = ok (.Err error)
  | _ => error = .InsufficientData

set_option maxHeartbeats 2000000 in
private theorem id_error (data : Slice U8) (strict : Bool) (ci : U8) (ctrl : ControlInformation) (reverse : Bool)
    (route : Route ci ctrl reverse) (tail : List U8) (wire : data.val = ci :: tail)
    (error : ApplicationLayerError) (bad : CheckedId tail reverse error) :
    UserDataBlock.parse data strict ⦃ result => result = .Err error ⦄ := by
  rw [dispatch data strict ci ctrl reverse route tail wire]
  unfold UserDataBlock.proof_dispatch_long
  conv =>
    lhs
    arg 1
    equals (ok reverse : Result Bool) => cases route <;> rfl
  simp only [bind_ok, core.slice.Slice.iter]
  apply spec_bind (ProductionShortIterator.contract.start data 1#usize)
  intro iter remaining
  simp [wire] at remaining
  rcases tail with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  all_goals
    apply spec_bind (ProductionShortIterator.contract.next iter _ remaining)
    rintro ⟨_, iter1⟩ ⟨rfl, next1⟩
    simp [CheckedId] at bad next1 ⊢
    try exact bad.symm
  all_goals
    apply spec_bind (ProductionShortIterator.contract.next iter1 _ next1)
    rintro ⟨_, iter2⟩ ⟨rfl, next2⟩
    simp at next2 ⊢
    try exact bad.symm
  all_goals
    apply spec_bind (ProductionShortIterator.contract.next iter2 _ next2)
    rintro ⟨_, iter3⟩ ⟨rfl, next3⟩
    simp at next3 ⊢
    try exact bad.symm
  all_goals
    apply spec_bind (ProductionShortIterator.contract.next iter3 _ next3)
    rintro ⟨_, iter4⟩ ⟨rfl, _⟩
    simp [id_order, bad]

theorem id_truncated (data : Slice U8) (strict : Bool) (ci : U8) (ctrl : ControlInformation) (reverse : Bool)
    (route : Route ci ctrl reverse) (tail : List U8) (wire : data.val = ci :: tail) (short : tail.length < 4) :
    UserDataBlock.parse data strict ⦃ result => result = .Err .InsufficientData ⦄ := by
  apply id_error data strict ci ctrl reverse route tail wire
  rcases tail with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp_all [CheckedId]
  omega

private theorem evaluated {α : Type} {computation : Result α} {post : α → Prop}
    (returns : computation ⦃ post ⦄) : ∃ x, computation = ok x ∧ post x := by
  cases h : computation <;> simp_all

theorem id_invalid (data : Slice U8) (strict : Bool) (ci : U8) (ctrl : ControlInformation) (reverse : Bool)
    (route : Route ci ctrl reverse) (a b c d : U8) (rest : List U8) (partialValue : Nat)
    (wire : data.val = ci :: a :: b :: c :: d :: rest)
    (invalid : MeterIdentification.decimalValue 0 (idBytes a b c d reverse).val.reverse = .error partialValue) :
    ∃ accumulator : U32, accumulator.val = partialValue ∧
      UserDataBlock.parse data strict ⦃ result =>
        result = .Err (.IdentificationNumberError (idBytes a b c d reverse) accumulator) ⦄ := by
  let digits := idBytes a b c d reverse
  have checked := MeterIdentification.identification_correct digits
  rw [show MeterIdentification.decimalValue 0 digits.val.reverse = .error partialValue from invalid] at checked
  obtain ⟨value, decoded, agrees⟩ := evaluated checked
  cases value with
  | Ok number => simp [MeterIdentification.hasValue] at agrees
  | Err error =>
    cases error <;> simp [MeterIdentification.hasValue] at agrees
    rename_i input accumulator
    obtain ⟨rfl, exactValue⟩ := agrees
    refine ⟨accumulator, exactValue.symm, ?_⟩
    apply id_error data strict ci ctrl reverse route _ wire
    change IdentificationNumber.from_bcd_hex_digits digits = _
    simp [IdentificationNumber.from_bcd_hex_digits, decoded]
    rfl

#print axioms id_order
#print axioms id_truncated
#print axioms id_invalid


private theorem valid_id (a b c d : U8) (reverse : Bool) (number : Nat)
    (valid : MeterIdentification.decimalValue 0 (idBytes a b c d reverse).val.reverse = .ok number) :
    ∃ id, IdentificationNumber.from_bcd_hex_digits (idBytes a b c d reverse) = ok (.Ok id) ∧
      id.number.val = number := by
  obtain ⟨result, decoded, agrees⟩ := evaluated (MeterIdentification.identification_correct (idBytes a b c d reverse))
  rw [valid] at agrees
  cases result with
  | Err error => cases error <;> simp [MeterIdentification.hasValue] at agrees
  | Ok value =>
    refine ⟨⟨value⟩, ?_, ?_⟩
    · simp [IdentificationNumber.from_bcd_hex_digits, decoded]
    · simpa [MeterIdentification.hasValue, eq_comm] using agrees

local macro "readByte " before:ident rep:ident after:ident remaining:ident : tactic =>
  `(tactic| (
    apply spec_bind (ProductionShortIterator.contract.next $before _ $rep)
    rintro ⟨value, $after⟩ ⟨found, $remaining⟩
    subst value
    simp at $remaining ⊢))

set_option maxHeartbeats 2000000 in
theorem complete_header (data : Slice U8) (strict : Bool) (ci : U8) (ctrl : ControlInformation) (reverse : Bool)
    (route : Route ci ctrl reverse) (a b c d m0 m1 version device access status low high : U8)
    (tail : List U8) (number : Nat)
    (wire : data.val = ci :: a :: b :: c :: d :: m0 :: m1 :: version :: device :: access :: status :: low :: high :: tail)
    (valid : MeterIdentification.decimalValue 0 (idBytes a b c d reverse).val.reverse = .ok number)
    (manufacturer : core.result.Result ManufacturerCode ApplicationLayerError)
    (medium : DeviceType)
    (make : LongTplHeader.manufacturer_from_wire (Array.make 2#usize [m0, m1]) reverse = ok manufacturer)
    (kind : DeviceType.Insts.CoreConvertFromU8.from device = ok medium) :
    UserDataBlock.parse data strict ⦃ result =>
      ∃ header payload, result = .Ok (.VariableDataStructureWithLongTplHeader none none header payload) ∧
        header.identification_number.number.val = number ∧ header.manufacturer = manufacturer ∧
        header.version = version ∧ header.device_type = medium ∧ header.lsb_order = reverse ∧
        header.short_tpl_header.control_information = ci ∧ header.short_tpl_header.access_number = access ∧
        header.short_tpl_header.status = status ∧
        header.short_tpl_header.configuration_field.raw.val = low.val + 256 * high.val ∧ payload.val = tail ⦄ := by
  obtain ⟨id, idDecoded, idValue⟩ := valid_id a b c d reverse number valid
  rw [dispatch data strict ci ctrl reverse route _ wire]
  unfold UserDataBlock.proof_dispatch_long
  conv =>
    lhs
    arg 1
    equals (ok reverse : Result Bool) => cases route <;> rfl
  simp only [bind_ok, core.slice.Slice.iter]
  apply spec_bind (ProductionShortIterator.contract.start data 1#usize)
  intro iter remaining
  simp [wire] at remaining
  readByte iter remaining iter1 next1
  readByte iter1 next1 iter2 next2
  readByte iter2 next2 iter3 next3
  readByte iter3 next3 iter4 next4
  simp [id_order, idDecoded]
  readByte iter4 next4 iter5 next5
  readByte iter5 next5 iter6 next6
  rw [make, bind_ok]
  readByte iter6 next6 iter7 next7
  readByte iter7 next7 iter8 next8
  rw [kind, bind_ok]
  readByte iter8 next8 iter9 next9
  readByte iter9 next9 iter10 next10
  apply spec_bind (OmsShortTransport.status_preserved status)
  rintro _ rfl
  readByte iter10 next10 iter11 next11
  readByte iter11 next11 iter12 next12

  have fits : (13#usize) ≤ data.len := by simp [UScalar.le_equiv, wire]
  simp [ConfigurationField.from_bytes]
  apply spec_bind (WireBytes.littleEndianWord low high)
  intro word exactWord
  simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, fits, idValue, exactWord]
  simp [List.slice, wire]

#print axioms complete_header


set_option maxHeartbeats 4000000 in
theorem partial_header (data : Slice U8) (strict : Bool) (ci : U8) (ctrl : ControlInformation) (reverse : Bool)
    (route : Route ci ctrl reverse) (a b c d : U8) (tail : List U8) (number : Nat)
    (wire : data.val = ci :: a :: b :: c :: d :: tail) (short : tail.length < 8)
    (valid : MeterIdentification.decimalValue 0 (idBytes a b c d reverse).val.reverse = .ok number)
    (manufacturers : ∀ x y : U8, ∃ result,
      LongTplHeader.manufacturer_from_wire (Array.make 2#usize [x, y]) reverse = ok result)
    (devices : ∀ x : U8, ∃ medium, DeviceType.Insts.CoreConvertFromU8.from x = ok medium) :
    UserDataBlock.parse data strict ⦃ result => result = .Err .InsufficientData ⦄ := by
  obtain ⟨_, idDecoded, _⟩ := valid_id a b c d reverse number valid
  rw [dispatch data strict ci ctrl reverse route _ wire]
  unfold UserDataBlock.proof_dispatch_long
  conv =>
    lhs
    arg 1
    equals (ok reverse : Result Bool) => cases route <;> rfl
  simp only [bind_ok, core.slice.Slice.iter]
  apply spec_bind (ProductionShortIterator.contract.start data 1#usize)
  intro iter remaining
  simp [wire] at remaining
  readByte iter remaining iter1 next1
  readByte iter1 next1 iter2 next2
  readByte iter2 next2 iter3 next3
  readByte iter3 next3 iter4 next4
  simp [id_order, idDecoded]
  rcases tail with _ | ⟨m0, _ | ⟨m1, _ | ⟨version, _ | ⟨device, _ | ⟨access, _ | ⟨status, _ |
    ⟨low, _ | ⟨high, payload⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at short
  all_goals try omega
  all_goals readByte iter4 next4 iter5 next5
  all_goals readByte iter5 next5 iter6 next6
  all_goals
    obtain ⟨_, decoded⟩ := manufacturers m0 m1
    rw [decoded, bind_ok]
  all_goals readByte iter6 next6 iter7 next7
  all_goals readByte iter7 next7 iter8 next8
  all_goals
    obtain ⟨_, decoded⟩ := devices device
    rw [decoded, bind_ok]
  all_goals readByte iter8 next8 iter9 next9
  all_goals readByte iter9 next9 iter10 next10
  all_goals
    apply spec_bind (OmsShortTransport.status_preserved status)
    rintro _ rfl
  all_goals readByte iter10 next10 iter11 next11
  readByte iter11 next11 iter12 next12

#print axioms partial_header



def agrees (ci : U8) (reverse : Bool) (tail : List U8) (result : App) : Prop :=
  match tail with
  | a :: b :: c :: d :: rest =>
    let digits := idBytes a b c d reverse
    match MeterIdentification.decimalValue 0 digits.val.reverse with
    | .error value => ∃ partialId : U32, partialId.val = value ∧
        result = .Err (.IdentificationNumberError digits partialId)
    | .ok number =>
      match rest with
      | m0 :: m1 :: version :: device :: access :: status :: low :: high :: payload =>
        ∃ header bytes, result = .Ok (.VariableDataStructureWithLongTplHeader none none header bytes) ∧
          header.identification_number.number.val = number ∧
          ProductionManufacturerCode.agrees (WireManufacturerOrder.word m0 m1 reverse) header.manufacturer ∧
          header.version = version ∧ DeviceType.Insts.CoreConvertFromU8.from device = ok header.device_type ∧
          header.lsb_order = reverse ∧ header.short_tpl_header.control_information = ci ∧
          header.short_tpl_header.access_number = access ∧ header.short_tpl_header.status = status ∧
          header.short_tpl_header.configuration_field.raw.val = low.val + 256 * high.val ∧ bytes.val = payload
      | _ => result = .Err .InsufficientData
  | _ => result = .Err .InsufficientData

set_option maxHeartbeats 2000000 in
theorem public_correct (data : Slice U8) (strict : Bool) (ci : U8) (ctrl : ControlInformation) (reverse : Bool)
    (route : Route ci ctrl reverse) (tail : List U8) (wire : data.val = ci :: tail) :
    UserDataBlock.parse data strict ⦃ agrees ci reverse tail ⦄ := by
  rcases tail with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  all_goals try exact id_truncated data strict ci ctrl reverse route _ wire (by simp)
  cases decoded : MeterIdentification.decimalValue 0 (idBytes a b c d reverse).val.reverse with
  | error value =>
    obtain ⟨part, valueEq, checked⟩ := id_invalid data strict ci ctrl reverse route a b c d rest value wire decoded
    obtain ⟨result, returns, failed⟩ := evaluated checked
    rw [returns]
    simp only [spec_ok, agrees, decoded]
    exact ⟨part, valueEq, failed⟩
  | ok number =>
    have manufacturers (x y : U8) : ∃ result, LongTplHeader.manufacturer_from_wire
        (Array.make 2#usize [x, y]) reverse = ok result := by
      obtain ⟨result, computed, _⟩ := evaluated (ProductionManufacturerCode.wire_code x y reverse)
      exact ⟨result, computed⟩
    rcases rest with _ | ⟨m0, _ | ⟨m1, _ | ⟨version, _ | ⟨device, _ | ⟨access, _ | ⟨status, _ |
      ⟨low, _ | ⟨high, tail⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try
      obtain ⟨result, returns, rejected⟩ := evaluated
        (partial_header data strict ci ctrl reverse route a b c d _ number wire (by simp) decoded
          manufacturers ProductionLongDevice.device_total)
      rw [returns]
      simpa only [spec_ok, agrees, decoded] using rejected
    obtain ⟨maker, make, correctMaker⟩ := evaluated (ProductionManufacturerCode.wire_code m0 m1 reverse)
    obtain ⟨medium, kind⟩ := ProductionLongDevice.device_total device
    obtain ⟨outcome, returns, header, bytes, block, id, makerEq, ver, mediumEq, order,
        tag, acc, flags, cfg, suffix⟩ := evaluated
      (complete_header data strict ci ctrl reverse route a b c d m0 m1 version device access status low high
        tail number wire decoded maker medium make kind)
    rw [returns]
    simp only [spec_ok, agrees, decoded]
    exact ⟨header, bytes, block, id, makerEq ▸ correctMaker, ver, mediumEq ▸ kind, order, tag, acc,
      flags, cfg, suffix⟩

#print axioms public_correct

end ProductionLongApplication
