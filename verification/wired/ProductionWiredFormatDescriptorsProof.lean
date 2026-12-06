import ProductionFormatPayloadReturnProof
import ProductionWiredFormatProof
import ProductionFormatVifTotalProof
import ProductionFormatValidationProof

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data wired_mbus_link_layer
open m_bus_application_layer application_message m_bus_core compact ProductionWiredRoot

namespace ProductionWiredFormat

theorem from_wire (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x69#u8 :: tail)) :
    ∃ frame body decoded, ProductionWired.carries control function address (0x69#u8 :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = 0x69#u8 :: tail ∧
      FormatFrame.parse (body.drop 1#usize) = ok decoded ∧
      ProductionFormatFrame.agrees ProductionFormatValidation.validDescriptors tail decoded ∧
      (∀ format, decoded = .Ok format → descriptorCoverage format) ∧
      parse strict wire = ok (ProductionWiredPayload.packetResult strict frame (applicationResult body decoded)) := by
  obtain ⟨frame, body, decoded, fields, carried, bytes, result, agreed, parsed⟩ :=
    exact_result wire strict control function address tail link _ descriptor_law
  refine ⟨frame, body, decoded, fields, carried, bytes, result, agreed, ?_, parsed⟩
  intro format accepted
  subst decoded
  exact accepted_partition _ _ agreed

#print axioms from_wire

end ProductionWiredFormat
