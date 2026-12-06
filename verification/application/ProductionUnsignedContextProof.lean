import ProductionUnsignedSelectorProof
import TypeCDispatchOnContext
import TypeCReaderOnContext

open Aeneas Aeneas.Std Result WP
open m_bus_application_layer m_bus_application_layer.data_record
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace ProductionUnsignedContext

def decodedField (width : Usize) : core.result.Result U64 DataRecordError →
    core.result.Result Data DataRecordError
  | .Err error => .Err error
  | .Ok value => .Ok ⟨some (.Number value.val.toUInt64.toFloat), width⟩

def agrees (input : List U8) (width : Usize) (msbFirst : Bool)
    (result : core.result.Result Data DataRecordError) : Prop :=
  ∃ exact, ProductionUnsignedInteger.agrees input width.val msbFirst exact ∧
    result = decodedField width exact

private theorem cast_model : ProductionFieldEncoding.FloatConversion := by
  intro value
  rfl

theorem normal_result {α : Type} {output : Result α} {pred : α → Prop}
    (checked : output ⦃ pred ⦄) : ∃ result, output = ok result ∧ pred result := by
  cases output with
  | ret result => exact ⟨result, rfl, (spec_ok _).mp checked⟩
  | div => exact ((spec_div).mp checked).elim
  | vis error next => exact ((spec_vis error next).mp checked).elim

theorem read_returns (input : Slice U8) (width : Usize) (msbFirst : Bool)
    (positive : 0 < width.val) (bounded : width.val ≤ 8) :
    ∃ result, read_unsigned_integer input width msbFirst = ok result ∧
      ProductionUnsignedInteger.agrees input.val width.val msbFirst result :=
  normal_result (ProductionUnsignedInteger.read_exact input width msbFirst positive bounded)

theorem signed (raw : RawDataRecordHeader) (coding : DataFieldCoding) (input : Slice U8)
    (msbFirst : Bool) (signed : ProductionUnsignedSelector.expected raw = false) :
    raw.proof_parse_contextual_field coding input msbFirst =
      coding.parse_with_order input msbFirst := by
  rw [RawDataRecordHeader.proof_parse_contextual_field, ProductionUnsignedSelector.selector_exact,
    signed, bind_ok]
  exact ProductionFieldEncoding.parse_signed coding input msbFirst

theorem unsigned_noninteger (raw : RawDataRecordHeader) (coding : DataFieldCoding)
    (input : Slice U8) (msbFirst : Bool) (unsigned : ProductionUnsignedSelector.expected raw = true)
    (noninteger : ProductionFieldEncoding.fixedWidth coding = none) :
    raw.proof_parse_contextual_field coding input msbFirst =
      coding.parse_with_order input msbFirst := by
  rw [RawDataRecordHeader.proof_parse_contextual_field, ProductionUnsignedSelector.selector_exact,
    unsigned, bind_ok]
  exact ProductionFieldEncoding.parse_unsigned_noninteger coding input msbFirst noninteger

theorem width_bounds (coding : DataFieldCoding) (width : Usize)
    (size : ProductionFieldEncoding.fixedWidth coding = some width) :
    0 < width.val ∧ width.val ≤ 8 := by
  cases coding <;> simp [ProductionFieldEncoding.fixedWidth] at size <;> subst width <;> decide

theorem unsigned_integer (raw : RawDataRecordHeader) (coding : DataFieldCoding)
    (input : Slice U8) (msbFirst : Bool) (width : Usize)
    (unsigned : ProductionUnsignedSelector.expected raw = true)
    (size : ProductionFieldEncoding.fixedWidth coding = some width) :
    raw.proof_parse_contextual_field coding input msbFirst ⦃ agrees input.val width msbFirst ⦄ := by
  have bounds := width_bounds coding width size
  obtain ⟨read, outcome, exactRead⟩ := read_returns input width msbFirst bounds.1 bounds.2
  rw [RawDataRecordHeader.proof_parse_contextual_field, ProductionUnsignedSelector.selector_exact,
    unsigned, bind_ok, ProductionFieldEncoding.parse_unsigned cast_model coding input msbFirst
      width size read outcome, spec_ok]
  refine ⟨read, exactRead, ?_⟩
  cases read <;> rfl

#print axioms signed
#print axioms unsigned_integer

end ProductionUnsignedContext
