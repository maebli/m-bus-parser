import FieldDecode

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace FieldDecode

def timeComponent (byte mask : U8) : SingleEveryOrInvalid U8 :=
  let value := byte &&& mask
  if value = mask then .Every else .Single value

def typeJOutcome : List U8 → core.result.Result Data DataRecordError
  | seconds :: minutes :: hours :: _ =>
    .Ok ⟨some (.Time (timeComponent seconds 63#u8) (timeComponent minutes 63#u8)
      (timeComponent hours 31#u8)), 3#usize⟩
  | _ => .Err .InsufficientData

theorem shift_zero (byte : U8) : byte >>> 0#i32 = ok byte := by
  rfl

def dateDay (byte marker : U8) : SingleEveryOrInvalid U8 :=
  let day : U8 := ⟨(byte.bv.extractLsb' 0 5).zeroExtend 8⟩
  if day = marker then .Every else .Single day

def dateMonth (byte : U8) : SingleEveryOrInvalid Month :=
  match (⟨(byte.bv.extractLsb' 0 4).zeroExtend 8⟩ : U8) with
  | 1#uscalar => .Single .January
  | 2#uscalar => .Single .February
  | 3#uscalar => .Single .March
  | 4#uscalar => .Single .April
  | 5#uscalar => .Single .May
  | 6#uscalar => .Single .June
  | 7#uscalar => .Single .July
  | 8#uscalar => .Single .August
  | 9#uscalar => .Single .September
  | 10#uscalar => .Single .October
  | 11#uscalar => .Single .November
  | 12#uscalar => .Single .December
  | _ => .Invalid

def calendarMonth (byte : U8) : SingleEveryOrInvalid Month :=
  let nibble : U8 := ⟨(byte.bv.extractLsb' 0 4).zeroExtend 8⟩
  if nibble = 15#u8 then .Every else dateMonth byte

def dateYear (day month : U8) : SingleEveryOrInvalid U16 :=
  let year := ((month.bv.extractLsb' 4 4) ++ (day.bv.extractLsb' 5 3)).zeroExtend 16
  if (⟨year⟩ : U16) = 127#u16 then .Every else .Single ⟨(2000#16 : BitVec 16) + year⟩

def typeGOutcome : List U8 → core.result.Result Data DataRecordError
  | day :: month :: _ => .Ok ⟨some (.Date (dateDay day 0#u8) (calendarMonth month) (dateYear day month)), 2#usize⟩
  | _ => .Err .InsufficientData

theorem day_bits (byte : U8) : byte &&& 31#u8 = ⟨(byte.bv.extractLsb' 0 5).zeroExtend 8⟩ := by
  apply congrArg (fun bits : BitVec 8 => (⟨bits⟩ : U8))
  change byte.bv &&& 31#8 = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have positions : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem month_bits (byte : U8) : byte &&& 15#u8 = ⟨(byte.bv.extractLsb' 0 4).zeroExtend 8⟩ := by
  apply congrArg (fun bits : BitVec 8 => (⟨bits⟩ : U8))
  change byte.bv &&& 15#8 = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have positions : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem day_shift (day : U8) : core.convert.num.FromU16U8.from (day &&& 224#u8) >>> 5#i32 =
      ok (⟨(day.bv &&& 224#8).zeroExtend 16 >>> 5⟩ : U16) := rfl

theorem month_shift (month : U8) : core.convert.num.FromU16U8.from (month &&& 240#u8) >>> 1#i32 =
      ok (⟨(month.bv &&& 240#8).zeroExtend 16 >>> 1⟩ : U16) := rfl

theorem year_bits (day month : U8) :
    ((⟨(day.bv &&& 224#8).zeroExtend 16 >>> 5⟩ : U16) |||
      (⟨(month.bv &&& 240#8).zeroExtend 16 >>> 1⟩ : U16)) =
      ⟨((month.bv.extractLsb' 4 4) ++ (day.bv.extractLsb' 5 3)).zeroExtend 16⟩ := by
  apply congrArg (fun bits : BitVec 16 => (⟨bits⟩ : U16))
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have positions : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by change i < 16 at hi; omega
  rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  all_goals (rw [BitVec.getElem_append (n := 4) (m := 3) (by decide)]; simp)

theorem date_year_add (year : BitVec 7) :
    2000#u16 + (⟨year.zeroExtend 16⟩ : U16) = ok ⟨2000#16 + year.zeroExtend 16⟩ := by
  have fits : (2000#u16 : U16).val + (⟨year.zeroExtend 16⟩ : U16).val ≤ U16.max := by
    have small := year.isLt
    change 2000 + (year.zeroExtend 16).toNat ≤ U16.max
    simp [U16.max, U16.numBits, BitVec.toNat_setWidth]
    omega
  have verified := UScalar.add_bv_spec (x := 2000#u16) (y := ⟨year.zeroExtend 16⟩)
    (by simpa [UScalar.max, U16.max, U16.numBits] using fits)
  cases result : (2000#u16 + (⟨year.zeroExtend 16⟩ : U16)) with
  | ret value =>
    rw [result, spec_ok] at verified
    congr 1
    cases value with
    | mk bits => exact (UScalar.mk.injEq _ _).mpr verified.2
  | vis effect continuation => simp [result] at verified
  | div => simp [result] at verified

theorem if_ok (condition : Prop) [Decidable condition] (yes no : A) :
    (if condition then ok yes else ok no) = ok (if condition then yes else no) := by
  by_cases h : condition <;> simp [h]

theorem calendarMonth_decoded (byte : U8) :
    parse_calendar_month byte = ok (calendarMonth byte) := by
  simp only [parse_calendar_month, lift, bind_ok, calendarMonth, dateMonth, ← month_bits]
  split
  · simp_all
  · split <;> simp_all

def typeFOutcome : List U8 → core.result.Result Data DataRecordError
  | minute :: hour :: day :: month :: _ =>
    .Ok ⟨some (.DateTime (dateDay day 0#u8) (calendarMonth month) (dateYear day month)
      (timeComponent hour 31#u8) (timeComponent minute 63#u8)), 4#usize⟩
  | _ => .Err .InsufficientData

def typeIOutcome : List U8 → core.result.Result Data DataRecordError
  | second :: minute :: hour :: day :: month :: _ :: _ =>
    .Ok ⟨some (.DateTimeWithSeconds (dateDay day 31#u8) (dateMonth month) (dateYear day month)
      (timeComponent hour 31#u8) (timeComponent minute 63#u8) (timeComponent second 63#u8)), 6#usize⟩
  | _ => .Err .InsufficientData

end FieldDecode
