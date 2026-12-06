import CompactTraversalOnFormatMessage
import DifeLengthOnFormatMessage
import HeaderExtensionOnFormatMessage

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.compact m_bus_application_layer.data_record
open m_bus_application_layer.value_information m_bus_application_layer.variable_user_data

namespace ProductionDescriptors

theorem decoded_size (input : Slice U8) (raw : RawDataRecordHeader)
    (decoded : rawHeader input = ok (.Ok raw)) :
    ∃ size, raw.get_size = ok size ∧ 0 < size.val ∧ size.val ≤ 278 := by
  have sized := ProductionHeaderExtension.returned_header_size
    ProductionDifeLength.dife_len_exact (fun _ => rfl) input raw decoded
  generalize evaluated : raw.get_size = result at sized
  cases result with
  | ret size => exact ⟨size, rfl, (spec_ok size).mp sized⟩
  | vis e k => exact False.elim ((spec_vis e k).mp sized)
  | div => exact False.elim (spec_div.mp sized)

def HeadersReturn (input : Slice U8) : Prop :=
  ∃ rawResult, rawHeader input = ok rawResult ∧
    match rawResult with
    | .Err _ => True
    | .Ok raw => ∃ metadata, processHeader raw = ok metadata

theorem stages_of_headers (input : Slice U8) (headers : HeadersReturn input) :
    DescriptorStages input := by
  obtain ⟨rawResult, rawRun, metadata⟩ := headers
  refine ⟨rawResult, rawRun, ?_⟩
  cases rawResult with
  | Err error => trivial
  | Ok raw =>
    obtain ⟨header, processed⟩ := metadata
    refine ⟨header, processed, ?_⟩
    cases header with
    | Err error => trivial
    | Ok _ =>
      obtain ⟨size, returned, _⟩ := decoded_size input raw rawRun
      exact ⟨size, returned⟩

theorem read_returns_of_headers (input : Slice U8) (headers : HeadersReturn input) :
    ∃ outcome, read_descriptor input = ok outcome :=
  read_returns input (stages_of_headers input headers)

theorem projected_returns_of_headers (cursor : FormatRecords)
    (headers : cursor.remaining.val ≠ [] → HeadersReturn cursor.remaining) :
    ∃ outcome, projectedNext cursor = ok outcome :=
  projected_returns cursor (fun nonempty => stages_of_headers cursor.remaining (headers nonempty))

#print axioms decoded_size
#print axioms read_returns_of_headers
#print axioms projected_returns_of_headers

end ProductionDescriptors
