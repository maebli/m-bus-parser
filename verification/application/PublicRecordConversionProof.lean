import PublicRecordConversion

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_record m_bus_application_layer.variable_user_data

namespace PublicRecordConversion

noncomputable abbrev withoutHeader :=
  DataRecord.Insts.CoreConvertTryFromSharedASliceU8DataRecordError.try_from

noncomputable abbrev withHeader :=
  DataRecord.Insts.CoreConvertTryFromPairSharedASliceU8SharedALongTplHeaderDataRecordError.try_from

theorem without_header (data : Slice U8) :
    withoutHeader data = Std.bind (DataRecord.parse data none 0#usize) (fun result => ok result.1) := rfl

theorem with_header (data : Slice U8) (header : LongTplHeader) :
    withHeader (data, header) = Std.bind (DataRecord.parse data (some header) 0#usize) (fun result => ok result.1) := rfl

theorem without_header_returns (data : Slice U8) (result : core.result.Result DataRecord DataRecordError)
    (returned : withoutHeader data = ok result) :
    ∃ consumed,
      DataRecord.parse data none 0#usize = ok (result, consumed) := by
  rw [without_header] at returned
  cases parsed : DataRecord.parse data none 0#usize with
  | ret value =>
    obtain ⟨actual, consumed⟩ := value
    have same : actual = result := by simpa [parsed] using returned
    exact ⟨consumed, by rw [same]⟩
  | vis effect continuation => simp [parsed] at returned
  | div => simp [parsed] at returned

theorem with_header_returns (data : Slice U8) (header : LongTplHeader)
    (result : core.result.Result DataRecord DataRecordError)
    (returned : withHeader (data, header) = ok result) :
    ∃ consumed,
      DataRecord.parse data (some header) 0#usize = ok (result, consumed) := by
  rw [with_header] at returned
  cases parsed : DataRecord.parse data (some header) 0#usize with
  | ret value =>
    obtain ⟨actual, consumed⟩ := value
    have same : actual = result := by simpa [parsed] using returned
    exact ⟨consumed, by rw [same]⟩
  | vis effect continuation => simp [parsed] at returned
  | div => simp [parsed] at returned

theorem without_header_spec (data : Slice U8)
    (post : core.result.Result DataRecord DataRecordError × Usize → Prop)
    (checked : DataRecord.parse data none 0#usize ⦃ post ⦄) :
    withoutHeader data ⦃ result => ∃ consumed, post (result, consumed) ⦄ := by
  rw [without_header]
  apply spec_bind checked
  rintro ⟨result, consumed⟩ holds
  exact (spec_ok _).2 ⟨consumed, holds⟩

theorem with_header_spec (data : Slice U8) (header : LongTplHeader)
    (post : core.result.Result DataRecord DataRecordError × Usize → Prop)
    (checked : DataRecord.parse data (some header) 0#usize ⦃ post ⦄) :
    withHeader (data, header) ⦃ result => ∃ consumed, post (result, consumed) ⦄ := by
  rw [with_header]
  apply spec_bind checked
  rintro ⟨result, consumed⟩ holds
  exact (spec_ok _).2 ⟨consumed, holds⟩

#print axioms without_header_spec
#print axioms with_header_spec
#print axioms without_header_returns
#print axioms with_header_returns

end PublicRecordConversion
