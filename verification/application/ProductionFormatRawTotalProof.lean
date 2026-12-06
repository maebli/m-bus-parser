import ProductionFormatDescriptorSizeProof
import ProductionRawHeaderTotalProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.compact m_bus_application_layer.data_record
open m_bus_application_layer.variable_user_data

namespace ProductionDescriptors

export ProductionRawHeaderTotal (raw_header_returns)

def MetadataReturns (input : Slice U8) : Prop :=
  ∀ raw, rawHeader input = ok (.Ok raw) → ∃ metadata, processHeader raw = ok metadata

theorem headers_return (ascii : ProductionVifWire.AsciiLaw) (input : Slice U8)
    (metadata : MetadataReturns input) : HeadersReturn input := by
  obtain ⟨result, decoded⟩ := raw_header_returns ascii input
  refine ⟨result, decoded, ?_⟩
  cases result with
  | Err error => trivial
  | Ok raw => exact metadata raw decoded

theorem read_returns_of_metadata (ascii : ProductionVifWire.AsciiLaw) (input : Slice U8)
    (metadata : MetadataReturns input) : ∃ outcome, read_descriptor input = ok outcome :=
  read_returns_of_headers input (headers_return ascii input metadata)

theorem projected_returns_of_metadata (ascii : ProductionVifWire.AsciiLaw) (cursor : FormatRecords)
    (metadata : cursor.remaining.val ≠ [] → MetadataReturns cursor.remaining) :
    ∃ outcome, projectedNext cursor = ok outcome :=
  projected_returns_of_headers cursor (fun nonempty =>
    headers_return ascii cursor.remaining (metadata nonempty))

#print axioms raw_header_returns
#print axioms read_returns_of_metadata
#print axioms projected_returns_of_metadata

end ProductionDescriptors
