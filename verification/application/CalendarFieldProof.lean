import CalendarWireValues

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace FieldDecode

theorem time_value (data : Slice U8) (header : Option LongTplHeader) :
    DataFieldCoding.parse .DateTimeTypeJ data header ⦃ result => result = typeJOutcome data.val ⦄ := by
  rcases wire : data.val with _ | ⟨seconds, _ | ⟨minutes, _ | ⟨hours, tail⟩⟩⟩
  all_goals simp [DataFieldCoding.parse, typeJOutcome, wire, Slice.len, Slice.index_usize, lift, shift_zero, spec_ok]
  have enough : ¬ tail.length + 1 + 1 + 1 < 3 := by omega
  by_cases s : seconds &&& 63#u8 = 63#u8 <;> by_cases m : minutes &&& 63#u8 = 63#u8 <;>
    by_cases h : hours &&& 31#u8 = 31#u8 <;> simp [s, m, h, enough, timeComponent, spec_ok]

#print axioms time_value

set_option maxHeartbeats 1000000 in
theorem date_type_g (input : Slice U8) (header : Option LongTplHeader) :
    DataFieldCoding.parse .DateTypeG input header ⦃ result => result = typeGOutcome input.val ⦄ := by
  rcases wire : input.val with _ | ⟨day, _ | ⟨month, tail⟩⟩
  all_goals simp [DataFieldCoding.parse, typeGOutcome, wire, Slice.len, Slice.index_usize, lift, shift_zero, spec_ok]
  simp only [day_shift, month_shift, if_ok, bind_ok, year_bits, date_year_add, calendarMonth_decoded, dateDay, dateYear,
    ← day_bits]
  split <;> simp_all

#print axioms date_type_g

set_option maxHeartbeats 1000000 in
theorem date_time_type_f (input : Slice U8) (header : Option LongTplHeader) :
    DataFieldCoding.parse .DateTimeTypeF input header ⦃ result => result = typeFOutcome input.val ⦄ := by
  rcases wire : input.val with _ | ⟨minute, _ | ⟨hour, _ | ⟨day, _ | ⟨month, tail⟩⟩⟩⟩
  all_goals simp [DataFieldCoding.parse, typeFOutcome, wire, Slice.len, Slice.index_usize, lift, shift_zero, spec_ok]
  have enough : ¬ tail.length + 1 + 1 + 1 + 1 < 4 := by omega
  simp only [enough, ite_false]
  simp only [day_shift, month_shift, if_ok, bind_ok, year_bits, date_year_add, calendarMonth_decoded, dateDay, timeComponent, dateYear,
    ← day_bits]
  split <;> simp_all

#print axioms date_time_type_f

set_option maxHeartbeats 1000000 in
theorem date_time_type_i (input : Slice U8) (header : Option LongTplHeader) :
    DataFieldCoding.parse .DateTimeTypeI input header ⦃ result => result = typeIOutcome input.val ⦄ := by
  rcases wire : input.val with _ | ⟨second, _ | ⟨minute, _ | ⟨hour, _ | ⟨day, _ | ⟨month, _ | ⟨sixth, tail⟩⟩⟩⟩⟩⟩
  all_goals simp [DataFieldCoding.parse, typeIOutcome, wire, Slice.len, Slice.index_usize, lift, shift_zero, spec_ok]
  have enough : ¬ tail.length + 1 + 1 + 1 + 1 + 1 + 1 < 6 := by omega
  simp only [enough, ite_false]
  simp only [day_shift, month_shift, if_ok, bind_ok, year_bits, date_year_add, dateDay, dateMonth, timeComponent, dateYear,
    ← day_bits, ← month_bits]
  split <;> simp_all
  all_goals split <;> simp_all

#print axioms date_time_type_i

theorem type_i_rejects_short_input (input : Slice U8) (header : Option LongTplHeader)
    (short : input.val.length < 6) :
    DataFieldCoding.parse .DateTimeTypeI input header ⦃ result => result = .Err .InsufficientData ⦄ := by
  apply spec_mono (date_time_type_i input header)
  intro result decoded
  rw [decoded]
  unfold typeIOutcome
  split
  · rename_i seconds minutes hours day month sixth tail wire
    simp [wire] at short
    omega
  · rfl

#print axioms type_i_rejects_short_input

end FieldDecode
