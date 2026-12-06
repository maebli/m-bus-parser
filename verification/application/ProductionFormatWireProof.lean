import ProductionFormatMessageProof
import ProductionFormatVifTotalProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_core compact

namespace ProductionFormatMessage

private theorem headers_return : ProductionFormatValidation.MetadataReturns :=
  fun bytes _ => ProductionDescriptors.metadata_returns bytes

theorem format_wire_result_with_scalar_ascii (wire : Slice U8) (strict : Bool) (head : wire.val.head? = some 0x69#u8) :
    (if strict then parse_application_layer_strict_afl wire else parse_application_layer wire)
      ⦃ publicAgreement wire ⦄ :=
  public_result wire strict head TrustedRustStdModel.slice_ascii_exact headers_return

theorem format_wire_partition_with_scalar_ascii (wire : Slice U8) (strict : Bool) (head : wire.val.head? = some 0x69#u8)
    (block : UserDataBlock)
    (accepted : (if strict then parse_application_layer_strict_afl wire else parse_application_layer wire) =
      ok (.Ok block)) :
    ∃ frame records last, FormatFrame.parse (wire.drop 1#usize) = ok (.Ok frame) ∧
      block = .ApplicationMessage ⟨0x69#u8, .Format, .None, none, none, wire.drop 1#usize⟩ ∧
      ProductionFormatValidation.Prefix ⟨frame.descriptors⟩ records last ∧ last.remaining.val = [] ∧
      records.flatMap (fun record => record.raw_bytes.val) = frame.descriptors.val ∧
      records.length ≤ frame.descriptors.val.length :=
  accepted_wire_partition wire strict head TrustedRustStdModel.slice_ascii_exact headers_return block accepted

#print axioms format_wire_result_with_scalar_ascii
#print axioms format_wire_partition_with_scalar_ascii

end ProductionFormatMessage
