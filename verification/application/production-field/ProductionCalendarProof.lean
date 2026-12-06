import CalendarOnProductionFields

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data
open FieldDecode

namespace ProductionCalendar

private theorem component (byte mask : U8) :
    DataFieldCoding.proof_time_component byte mask mask = ok (timeComponent byte mask) := by
  simp only [DataFieldCoding.proof_time_component, lift, bind_ok, shift_zero, timeComponent]
  split <;> rfl

private theorem dateComponent (byte marker : U8) :
    DataFieldCoding.proof_time_component byte 31#u8 marker = ok (dateDay byte marker) := by
  simp only [DataFieldCoding.proof_time_component, lift, bind_ok, shift_zero, dateDay, ← day_bits]
  split <;> rfl

private theorem monthI (byte : U8) :
    DataFieldCoding.proof_type_i_month byte = ok (dateMonth byte) := by
  simp only [DataFieldCoding.proof_type_i_month, lift, bind_ok, dateMonth, ← month_bits]
  split <;> simp_all

private theorem atIndex (input : Slice U8) (index : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) input index = ok (input.val[index.val]?) := by
  rfl

private theorem year (input : Slice U8) (di mi : Usize) (day month : U8)
    (d : input.val[di.val]? = some day) (m : input.val[mi.val]? = some month) :
    DataFieldCoding.proof_year input di mi = ok (dateYear day month) := by
  simp only [DataFieldCoding.proof_year, atIndex,
    d, m, bind_ok, core.option.OptionShared0T.copied, core.option.Option.unwrap_or,
    lift, day_shift, month_shift, year_bits, date_year_add, dateYear]
  split <;> rfl

theorem dateG (input : Slice U8) (order : Bool) :
    DataFieldCoding.parse_with_order .DateTypeG input order = ok (typeGOutcome input.val) := by
  rcases wire : input.val with _ | ⟨day, _ | ⟨month, tail⟩⟩
  all_goals simp [DataFieldCoding.parse_with_order, DataFieldCoding.proof_calendar_g, typeGOutcome,
    core.slice.Slice.first, wire, atIndex, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
    dateComponent, calendarMonth_decoded]
  rw [year input 0#usize 1#usize day month (by simp [wire]) (by simp [wire]), bind_ok]

theorem timeJ (input : Slice U8) (order : Bool) :
    DataFieldCoding.parse_with_order .DateTimeTypeJ input order = ok (typeJOutcome input.val) := by
  rcases wire : input.val with _ | ⟨s, _ | ⟨m, _ | ⟨h, tail⟩⟩⟩
  all_goals simp [DataFieldCoding.parse_with_order, DataFieldCoding.proof_calendar_j, typeJOutcome,
    core.slice.Slice.first, wire, atIndex, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, component]

theorem dateTimeF (input : Slice U8) (order : Bool) :
    DataFieldCoding.parse_with_order .DateTimeTypeF input order = ok (typeFOutcome input.val) := by
  rcases wire : input.val with _ | ⟨mi, _ | ⟨h, _ | ⟨day, _ | ⟨month, tail⟩⟩⟩⟩
  all_goals simp [DataFieldCoding.parse_with_order, DataFieldCoding.proof_calendar_f, typeFOutcome,
    core.slice.Slice.first, wire, atIndex, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
    component, dateComponent, calendarMonth_decoded]
  rw [year input 2#usize 3#usize day month (by simp [wire]) (by simp [wire]), bind_ok]

theorem dateTimeI (input : Slice U8) (order : Bool) :
    DataFieldCoding.parse_with_order .DateTimeTypeI input order = ok (typeIOutcome input.val) := by
  rcases wire : input.val with _ | ⟨s, _ | ⟨mi, _ | ⟨h, _ | ⟨day, _ | ⟨month, _ | ⟨extra, tail⟩⟩⟩⟩⟩⟩
  all_goals simp [DataFieldCoding.parse_with_order, DataFieldCoding.proof_calendar_i, typeIOutcome,
    Slice.len, core.slice.Slice.first, wire, atIndex, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
    component, monthI]
  have enough : ¬ tail.length + 1 + 1 + 1 + 1 + 1 + 1 < 6 := by omega
  simp only [enough, ↓reduceIte]
  rw [year input 3#usize 4#usize day month (by simp [wire]) (by simp [wire]), bind_ok]
  simp [timeComponent, dateDay, ← day_bits]

#print axioms dateG
#print axioms dateTimeI

end ProductionCalendar
