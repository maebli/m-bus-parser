import ProductionWiredFieldExtent
import ProductionUnsignedContextProof

open Aeneas Aeneas.Std Result WP m_bus_parser
open m_bus_application_layer data_record data_information variable_user_data
open ProductionWiredFieldExtent

namespace ProductionContextualFieldExtent

theorem exact (coding : DataFieldCoding) (fallback : CodingExtent coding)
    (raw : RawDataRecordHeader) (input : Slice U8) (msbFirst : Bool) :
    raw.proof_parse_contextual_field coding input msbFirst ⦃ FieldExtent input ⦄ := by
  cases selected : ProductionUnsignedSelector.expected raw with
  | false =>
    rw [ProductionUnsignedContext.signed raw coding input msbFirst selected]
    exact fallback input msbFirst
  | true =>
    cases size : ProductionFieldEncoding.fixedWidth coding with
    | none =>
      rw [ProductionUnsignedContext.unsigned_noninteger raw coding input msbFirst selected size]
      exact fallback input msbFirst
    | some width =>
      apply spec_mono
        (ProductionUnsignedContext.unsigned_integer raw coding input msbFirst width selected size)
      rintro result ⟨read, determined, rfl⟩
      cases read with
      | Err _ => trivial
      | Ok _ => exact determined.1

#print axioms exact

end ProductionContextualFieldExtent
