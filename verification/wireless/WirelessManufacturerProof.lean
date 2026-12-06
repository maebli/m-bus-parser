import ManufacturerCodeProof
import IdentificationProof
import DeviceTotal

open Aeneas Aeneas.Std Result WP wireless_mbus_link_layer wireless_mbus_link_layer.m_bus_core

namespace WirelessAddress

def wordAt (data : List U8) : BitVec 16 :=
  BitVec.fromLEBytes [data[0]!.bv, data[1]!.bv]

def addressNumber (data : List U8) : Except Nat Nat :=
  MeterIdentification.decimalValue 0 [data[5]!, data[4]!, data[3]!, data[2]!]

def validManufacturer (data : List U8) : Prop :=
  ∀ value ∈ PackedManufacturer.fields (wordAt data).toNat, PackedManufacturer.letterField value

def deviceCode (device ci : U8) : Nat :=
  if 160 ≤ ci.val ∧ ci.val ≤ 175 then (device.val / 16) &&& 15 else device.val

def agrees (data : List U8) : core.result.Result ManufacturerId wireless_mbus_link_layer.FrameError → Prop
  | .Err .TooShort =>
    data.length < 2 ∨ validManufacturer data ∧
      (data.length < 9 ∨ ∃ partialValue, addressNumber data = .error partialValue)
  | .Err (.InvalidManufacturerCode word) =>
    2 ≤ data.length ∧ word.bv = wordAt data ∧ ¬validManufacturer data
  | .Err _ => False
  | .Ok id =>
    9 ≤ data.length ∧ validManufacturer data ∧
    id.manufacturer_code.code.val =
      (PackedManufacturer.fields (wordAt data).toNat).map (fun value => Char.ofNat (value + 64)) ∧
    addressNumber data = .ok id.identification_number.number.val ∧
    id.version = data[6]! ∧
    (∃ code : U8, code.val = deviceCode data[7]! data[8]! ∧
      DeviceType.Insts.CoreConvertFromU8.from code = ok id.device_type) ∧
    id.is_unique_globally = decide ((wordAt data &&& 32768#16) = 0#16)

private theorem decodedNumber (digits : Aeneas.Std.Array U8 4#usize) :
    IdentificationNumber.from_bcd_hex_digits digits ⦃ outcome =>
      match MeterIdentification.decimalValue 0 digits.val.reverse, outcome with
      | .ok expected, .Ok id => id.number.val = expected
      | .error _, .Err _ => True
      | _, _ => False ⦄ := by
  unfold IdentificationNumber.from_bcd_hex_digits
  apply spec_bind (MeterIdentification.identification_correct digits)
  intro output known
  cases output with
  | Ok number => simp_all [MeterIdentification.hasValue, core.result.Result.Insts.CoreOpsTry.branch, spec_ok]
  | Err error =>
    cases error <;> simp_all [MeterIdentification.hasValue, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, spec_ok]

theorem manufacturer_id_correct (data : Slice U8) :
    ManufacturerId.Insts.CoreConvertTryFromShared0SliceU8FrameError.try_from data
      ⦃ agrees data.val ⦄ := by
  unfold ManufacturerId.Insts.CoreConvertTryFromShared0SliceU8FrameError.try_from
  dsimp only
  split
  · simp [spec_ok, agrees, show data.val.length < 2 by scalar_tac]
  · have wordFits : 2 ≤ data.val.length := by scalar_tac
    step
    step
    step
    have word : manufacturer_field.bv = wordAt data.val := by
      change manufacturer_field.bv = BitVec.fromLEBytes [i1.bv, i2.bv] at manufacturer_field_post
      unfold wordAt
      rw [getElem!_pos data.val 0 (by omega), getElem!_pos data.val 1 (by omega), ← i1_post, ← i2_post]
      exact manufacturer_field_post
    have wordVal : manufacturer_field.val = (wordAt data.val).toNat := congrArg BitVec.toNat word
    apply spec_bind (PackedManufacturer.from_id_correct manufacturer_field)
    intro output checked
    cases output with
    | Err error =>
      cases error <;> simp_all [PackedManufacturer.hasCode, validManufacturer, spec_ok, agrees]
    | Ok code =>
      have accepted : validManufacturer data.val ∧
          code.code.val = (PackedManufacturer.fields (wordAt data.val).toNat).map (fun v => Char.ofNat (v + 64)) := by
        simpa [PackedManufacturer.hasCode, validManufacturer, wordVal] using checked
      by_cases short : data.val.length < 9
      · simp [short, spec_ok, agrees, accepted]
      · simp [short]
        step
        step
        step
        step
        have digits : MeterIdentification.decimalValue 0
            ([i4, i5, i6, i7] : List U8).reverse = addressNumber data.val := by
          simp [addressNumber, i4_post, i5_post, i6_post, i7_post, getElem!_pos data.val 2 (by omega),
            getElem!_pos data.val 3 (by omega), getElem!_pos data.val 4 (by omega), getElem!_pos data.val 5 (by omega)]
        apply spec_bind (decodedNumber _)
        intro result known
        simp only [Aeneas.Std.Array.make_val] at known
        rw [digits] at known
        cases result with
        | Err error =>
          cases number : addressNumber data.val <;> simp_all [spec_ok, agrees]
        | Ok number =>
          cases numberSpec : addressNumber data.val with
          | error value => simp [numberSpec] at known
          | ok value =>
            have numberValue : number.number.val = value := by simpa [numberSpec] using known
            step as ⟨device, device_post⟩
            step
            have byte : device = data.val[7]! := by
              rw [getElem!_pos data.val 7 (by omega), ← device_post]
            have ci : ci_byte = data.val[8]! := by
              rw [getElem!_pos data.val 8 (by omega), ← ci_byte_post]
            have encryption :
                (if 160 ≤ ci_byte.val then if ci_byte.val ≤ 175 then ok true else ok false
                  else ok false) ⦃ encrypted => encrypted = decide (160 ≤ ci_byte.val ∧ ci_byte.val ≤ 175) ⦄ := by
              by_cases lower : 160 ≤ ci_byte.val <;> by_cases upper : ci_byte.val ≤ 175 <;>
                simp [lower, upper, spec_ok]
            apply spec_bind encryption
            intro encrypted flag
            have selected :
                (if encrypted then
                    do
                      let shifted ← device >>> 4#i32
                      ok (shifted &&& 15#u8)
                  else ok device) ⦃ result => result.val = deviceCode device ci_byte ⦄ := by
              by_cases inRange : 160 ≤ ci_byte.val ∧ ci_byte.val ≤ 175
              · simp [flag, inRange, deviceCode]
                step
                simp [UScalar.val_and, shifted_post, Nat.shiftRight_eq_div_pow]
              · simp [flag, inRange, deviceCode, spec_ok]
            apply spec_bind selected
            intro deviceByte sourced
            step
            apply spec_bind (wireless_device_total deviceByte)
            intro deviceType converted
            have version : i8 = data.val[6]! := by
              rw [getElem!_pos data.val 6 (by omega), ← i8_post]
            have unique :
                (manufacturer_field &&& ~~~ManufacturerCode.CODE_MASK = 0#u16) ↔
                  (wordAt data.val &&& 32768#16) = 0#16 := by
              simp [U16.eq_equiv_bv_eq, word, ManufacturerCode.CODE_MASK]
            simp [lift, agrees, spec_ok, accepted, numberSpec, numberValue, version, unique, show 9 ≤ data.val.length by omega]
            exact ⟨deviceByte, by simpa only [byte, ci, List.getElem!_eq_getElem?_getD] using sourced, converted⟩

#print axioms manufacturer_id_correct

private theorem same_id (wire : List U8) (left right : ManufacturerId)
    (leftAgrees : agrees wire (.Ok left)) (rightAgrees : agrees wire (.Ok right)) :
    left = right := by
  obtain ⟨_, _, codeLeft, numberLeft, versionLeft, ⟨byteLeft, rawLeft, deviceLeft⟩, globalLeft⟩ := leftAgrees
  obtain ⟨_, _, codeRight, numberRight, versionRight, ⟨byteRight, rawRight, deviceRight⟩, globalRight⟩ := rightAgrees
  have sameBytes := (Aeneas.Std.Array.eq_iff _ _).2 (codeLeft.trans codeRight.symm)
  have sameNumber := UScalar.eq_of_val_eq (Except.ok.inj (numberLeft.symm.trans numberRight))
  have sameDevice : left.device_type = right.device_type := by
    rw [UScalar.eq_of_val_eq (rawLeft.trans rawRight.symm)] at deviceLeft
    simpa using deviceLeft.symm.trans deviceRight
  have sameVersion := versionLeft.trans versionRight.symm
  have sameGlobal := globalLeft.trans globalRight.symm
  rcases left with ⟨⟨leftCode⟩, ⟨leftNumber⟩, leftDevice, leftVersion, leftGlobal⟩
  rcases right with ⟨⟨rightCode⟩, ⟨rightNumber⟩, rightDevice, rightVersion, rightGlobal⟩
  simp_all

theorem agrees_unique (wire : List U8) (left right : core.result.Result ManufacturerId wireless_mbus_link_layer.FrameError)
    (leftAgrees : agrees wire left) (rightAgrees : agrees wire right) : left = right := by
  cases left with
  | Ok left =>
    cases right with
    | Ok right => exact congrArg core.result.Result.Ok (same_id wire left right leftAgrees rightAgrees)
    | Err error =>
      cases error <;> simp [agrees] at rightAgrees
      all_goals rcases leftAgrees with ⟨_, _, _, _, _, _, _⟩
      all_goals grind
  | Err error =>
    cases right with
    | Ok right =>
      cases error <;> simp [agrees] at leftAgrees
      all_goals rcases rightAgrees with ⟨_, _, _, _, _, _, _⟩
      all_goals grind
    | Err other =>
      cases error <;> cases other <;> simp_all [agrees]
      all_goals grind

#print axioms agrees_unique

end WirelessAddress
