import ProductionWirelessAddress

open Aeneas Aeneas.Std Result WP wireless_mbus_link_layer wireless_mbus_link_layer.m_bus_core

namespace ProductionWirelessAddress

def deviceCode (manufacturer : U16) (device ci : U8) : U8 :=
  if manufacturer &&& 32767#u16 = 0x5068#u16 ∧ 160 ≤ ci.val ∧ ci.val ≤ 175 then (⟨device.bv >>> 4⟩ : U8) &&& 15#u8 else device

theorem other_manufacturer_uses_full_byte (manufacturer : U16) (device ci : U8)
    (other : manufacturer &&& 32767#u16 ≠ 0x5068#u16) :
    deviceCode manufacturer device ci = device := by simp [deviceCode, other]

theorem techem_device_type (device ci : U8) (manufacturer : U16)
    (techem : manufacturer &&& 32767#u16 = 0x5068#u16) :
    deviceCode manufacturer device ci =
      if 160 ≤ ci.val ∧ ci.val ≤ 175 then (⟨device.bv >>> 4⟩ : U8) &&& 15#u8 else device := by
  simp [deviceCode, techem]

private def toManufacturerId (manufacturer : U16) (code : ManufacturerCode)
    (id : IdentificationNumber) (version device ci : U8) :
    Result (core.result.Result ManufacturerId wireless_mbus_link_layer.FrameError) := do
  let kind ← DeviceType.Insts.CoreConvertFromU8.from (deviceCode manufacturer device ci)
  ok (.Ok ⟨code, id, kind, version, manufacturer &&& 32768#u16 = 0#u16⟩)

private def decodeDigits (manufacturer : U16) (code : ManufacturerCode) :
    List U8 → Result (core.result.Result ManufacturerId wireless_mbus_link_layer.FrameError)
  | a :: b :: c :: d :: tail => do
    let result ← IdentificationNumber.from_bcd_hex_digits (Array.make 4#usize [a,b,c,d])
    match result with
    | .Ok id =>
      match tail with
      | version :: device :: ci :: _ => toManufacturerId manufacturer code id version device ci
      | _ => ok (.Err .TooShort)
    | .Err _ => ok (.Err .TooShort)
  | _ => ok (.Err .TooShort)

def decodeWith
    (manufacturer : U16 → Result (core.result.Result ManufacturerCode ApplicationLayerError)) :
    List U8 → Result (core.result.Result ManufacturerId wireless_mbus_link_layer.FrameError)
  | low :: high :: tail => do
    let word := core.num.U16.from_le_bytes (Array.make 2#usize [low,high])
    let result ← manufacturer word
    match result with
    | .Ok code => decodeDigits word code tail
    | .Err _ => ok (.Err (.InvalidManufacturerCode word))
  | _ => ok (.Err .TooShort)

noncomputable abbrev decode := decodeWith ManufacturerCode.from_id

private theorem range_test (ci : U8) :
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU8 core.cmp.PartialOrdU8
      core.cmp.PartialOrdU8 ⟨160#u8, 175#u8, false⟩ ci =
        ok (decide (160 ≤ ci.val ∧ ci.val ≤ 175)) := by
  simp [core.ops.range.RangeInclusive.contains, core.ops.range.RangeBounds.contains.default,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound,
    core.cmp.impls.PartialOrdU8.le]
  split <;> simp_all

@[local simp] private theorem from_index (bytes : List U8) (fits : bytes.length ≤ Usize.max)
    (i : Nat) (inside : i < (Slice.from bytes fits).val.length) :
    (Slice.from bytes fits)[i]'inside = bytes[i]'(by simpa using inside) := by
  apply Option.some.inj
  rw [Slice.getElem_Nat_eq, ← List.getElem?_eq_getElem inside,
    ← List.getElem?_eq_getElem (by simpa using inside), Slice.from_val]
  exact inside

theorem source_exact (data : Slice U8) :
    ManufacturerId.Insts.CoreConvertTryFromShared0SliceU8FrameError.try_from data = decode data.val := by
  suffices every : ∀ (bytes : List U8) (fits : bytes.length ≤ Usize.max),
      ManufacturerId.Insts.CoreConvertTryFromShared0SliceU8FrameError.try_from (Slice.from bytes fits) = decode bytes by
    have fromBytes := Slice.ext data (Slice.from data.val data.length_ineq) (by simp)
    simpa only [← fromBytes] using every data.val data.length_ineq
  intro bytes fits
  unfold ManufacturerId.Insts.CoreConvertTryFromShared0SliceU8FrameError.try_from
  rcases bytes with _ | ⟨low, _ | ⟨high, rest⟩⟩
  all_goals simp [core.slice.Slice.iter, core.slice.iter.IteratorSliceIter.next, Aeneas.Std.Slice.len,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    lift, decode, decodeWith]
  congr 1
  funext maker
  cases maker with
  | Err error =>
    simp [core.result.Result.map_err,
      TryFromManufacturerIdShared0SliceU8FrameError.try_from.closure.Insts.CoreOpsFunctionFnOnceTupleApplicationLayerErrorFrameError.call_once]
    rfl
  | Ok code =>
    rcases rest with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
    all_goals simp [decodeDigits]
    congr 1
    funext identification
    cases identification with
    | Err error =>
      simp [core.result.Result.map_err,
          TryFromManufacturerIdShared0SliceU8FrameError.try_from.closure_1.Insts.CoreOpsFunctionFnOnceTupleApplicationLayerErrorFrameError.call_once]
    | Ok id =>
      rcases tail with _ | ⟨version, _ | ⟨device, _ | ⟨ci, remainder⟩⟩⟩
      all_goals simp [core.slice.Slice.get]
      simp [core.ops.range.RangeInclusive.new, range_test]
      split
      · rename_i techem
        simp [ManufacturerCode.CODE_MASK] at techem
        change core.num.U16.from_le_bytes (Array.make 2#usize [low, high]) &&& 32767#u16 = 0x5068#u16 at techem
        by_cases vendorRange : 160 ≤ ci.val ∧ ci.val ≤ 175
        · simp [techem, vendorRange, toManufacturerId, deviceCode, ManufacturerCode.CODE_MASK]
          change (do
            let i ← device >>> 4#i32
            let dt ← DeviceType.Insts.CoreConvertFromU8.from (i &&& 15#u8)
            ok (core.result.Result.Ok
              (⟨code, id, dt, version,
                core.num.U16.from_le_bytes (Array.make 2#usize [low, high]) &&& 32768#u16 = 0#u16⟩ : ManufacturerId)
              : core.result.Result ManufacturerId wireless_mbus_link_layer.FrameError)) = _
          have shift : (device >>> 4#i32) = ok (⟨device.bv >>> 4⟩ : U8) := rfl
          rw [shift]
          simp
          rfl
        · simp [techem, vendorRange, toManufacturerId, deviceCode, ManufacturerCode.CODE_MASK]
          rfl
      · rename_i techem
        simp [ManufacturerCode.CODE_MASK] at techem
        change ¬ (core.num.U16.from_le_bytes (Array.make 2#usize [low, high])).val &&& 32767 = 20584 at techem
        have ordinary : ¬ core.num.U16.from_le_bytes (Array.make 2#usize [low, high]) &&& 32767#u16 = 0x5068#u16 := by
          intro eq
          exact techem (by simpa using congrArg UScalar.val eq)
        simp [ManufacturerCode.CODE_MASK, ordinary, toManufacturerId, deviceCode]
        rfl

def ManufacturerTotal : Prop :=
  ∀ word, ∃ result, ManufacturerCode.from_id word = ok result

def IdentificationTotal : Prop :=
  ∀ digits, ∃ result, IdentificationNumber.from_bcd_hex_digits digits = ok result

def DeviceTotal : Prop :=
  ∀ byte, ∃ result, DeviceType.Insts.CoreConvertFromU8.from byte = ok result

theorem decode_total (bytes : List U8) (manufacturer : ManufacturerTotal)
    (identification : IdentificationTotal) (deviceType : DeviceTotal) :
    ∃ parsed, decode bytes = ok parsed ∧ (∀ id, parsed = .Ok id → 9 ≤ bytes.length) := by
  rcases bytes with _ | ⟨low, _ | ⟨high, rest⟩⟩
  · simp [decode, decodeWith]
  · simp [decode, decodeWith]
  · obtain ⟨code, decoded⟩ := manufacturer (core.num.U16.from_le_bytes (Array.make 2#usize [low, high]))
    cases code with
    | Err reason => simp [decode, decodeWith, decoded]
    | Ok code =>
      simp [decode, decodeWith, decoded]
      rcases rest with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
      all_goals simp [decodeDigits]
      obtain ⟨id, found⟩ := identification (Array.make 4#usize [a, b, c, d])
      cases id with
      | Err reason => simp [found]
      | Ok id =>
        simp [found]
        rcases tail with _ | ⟨version, _ | ⟨device, _ | ⟨ci, remainder⟩⟩⟩
        all_goals simp
        obtain ⟨kind, typed⟩ := deviceType (deviceCode (core.num.U16.from_le_bytes (Array.make 2#usize [low, high])) device ci)
        simp [toManufacturerId, typed]

#print axioms source_exact
#print axioms decode_total

end ProductionWirelessAddress
