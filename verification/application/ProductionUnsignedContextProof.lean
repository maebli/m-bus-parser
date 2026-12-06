import ProductionUnsignedSelectorProof
import TypeCDispatchOnContext
import TypeCReaderOnContext
import DifeLengthOnTypeC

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

private theorem normal_result {α : Type} {output : Result α} {pred : α → Prop}
    (checked : output ⦃ pred ⦄) : ∃ result, output = ok result ∧ pred result := by
  cases output with
  | ret result => exact ⟨result, rfl, (spec_ok _).mp checked⟩
  | div => exact ((spec_div).mp checked).elim
  | vis error next => exact ((spec_vis error next).mp checked).elim

private theorem read_returns (input : Slice U8) (width : Usize) (msbFirst : Bool)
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

private theorem width_bounds (coding : DataFieldCoding) (width : Usize)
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

theorem exact_accessor (record : DataRecord) (dif : DataInformation) (msbFirst : Bool)
    (headerSize width : Usize)
    (difPresent : record.data_record_header.processed_data_record_header.data_information = some dif)
    (unsigned : ProductionUnsignedSelector.expected record.data_record_header.raw_data_record_header = true)
    (size : ProductionFieldEncoding.fixedWidth dif.data_field_coding = some width)
    (headerRead : record.data_record_header.raw_data_record_header.get_size = ok headerSize)
    (fits : headerSize.val ≤ record.raw_bytes.val.length) :
    record.unsigned_integer_value msbFirst ⦃ value =>
      ∃ exact, ProductionUnsignedInteger.agrees (record.raw_bytes.val.drop headerSize.val) width.val
        msbFirst exact ∧ value = (match exact with | .Ok magnitude => some magnitude | .Err _ => none) ⦄ := by
  have bounds := width_bounds dif.data_field_coding width size
  obtain ⟨read, outcome, exactRead⟩ :=
    read_returns (record.raw_bytes.drop headerSize) width msbFirst bounds.1 bounds.2
  cases read <;>
    simp [DataRecord.unsigned_integer_value, DataRecord.data_information,
    core.option.Option.as_ref, difPresent, ProductionUnsignedSelector.selector_exact, unsigned,
    ProductionFieldEncoding.fixed_width, size, headerRead, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get, fits,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch, outcome, spec_ok]
  all_goals exact ⟨_, by simpa [Slice.drop] using exactRead, rfl⟩

theorem exact_accessor_from_raw (record : DataRecord) (dif : DataInformation) (msbFirst : Bool)
    (width : Usize)
    (difPresent : record.data_record_header.processed_data_record_header.data_information = some dif)
    (unsigned : ProductionUnsignedSelector.expected record.data_record_header.raw_data_record_header = true)
    (size : ProductionFieldEncoding.fixedWidth dif.data_field_coding = some width)
    (fits : ProductionRawHeader.rawSize record.data_record_header.raw_data_record_header ≤
      record.raw_bytes.val.length) :
    record.unsigned_integer_value msbFirst ⦃ value =>
      ∃ exact, ProductionUnsignedInteger.agrees
        (record.raw_bytes.val.drop
          (ProductionRawHeader.rawSize record.data_record_header.raw_data_record_header)) width.val
        msbFirst exact ∧ value = (match exact with | .Ok magnitude => some magnitude | .Err _ => none) ⦄ := by
  have wireFits : record.raw_bytes.val.length ≤ Usize.max := by scalar_tac
  have first : ProductionRawHeader.SliceFirst := by
    intro bytes
    rfl
  obtain ⟨headerSize, headerRead, expectedSize, _⟩ := normal_result
    (ProductionRawHeader.raw_exact ProductionDifeLength.dife_len_exact first
      record.data_record_header.raw_data_record_header (Nat.le_trans fits wireFits))
  simpa only [expectedSize] using exact_accessor record dif msbFirst headerSize width
    difPresent unsigned size headerRead (by omega)

#print axioms signed
#print axioms unsigned_integer
#print axioms exact_accessor_from_raw

end ProductionUnsignedContext
