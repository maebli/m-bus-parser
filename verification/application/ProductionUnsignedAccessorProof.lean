import ProductionUnsignedContextProof
import DifeLengthOnTypeC

open Aeneas Aeneas.Std Result WP
open m_bus_application_layer m_bus_application_layer.data_record
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace ProductionUnsignedContext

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

#print axioms exact_accessor_from_raw

end ProductionUnsignedContext
