import ProductionVifWireProof
import ProductionPrimaryVifProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.value_information

namespace ProductionVifWire

theorem primary_block (first : SliceFirst) (input : Slice U8) (byte : U8) (tail : List U8)
    (wire : input.val = byte :: tail) (low : byte.val < 128)
    (supported : ProductionPrimaryVif.admits byte) :
    rawVif input = ok (.Ok ⟨⟨byte⟩, none, none⟩) := by
  apply single_byte_block first input byte tail wire low
  have := supported.1
  omega

theorem primary_metadata (first : SliceFirst) (input : Slice U8) (byte : U8) (tail : List U8)
    (wire : input.val = byte :: tail) (low : byte.val < 128)
    (supported : ProductionPrimaryVif.admits byte) :
    (do
      let block ← rawVif input
      match block with
      | .Err error => ok (core.result.Result.Err error)
      | .Ok block =>
        ValueInformation.Insts.CoreConvertTryFromShared0ValueInformationBlockDataInformationError.try_from block)
      ⦃ result => match result with
        | .Err _ => False
        | .Ok decoded => ProductionPrimaryVif.publicAgrees (byte.val % 128) decoded ⦄ := by
  rw [primary_block first input byte tail wire low supported, bind_ok]
  exact ProductionPrimaryVif.without_extensions byte supported

#print axioms primary_block
#print axioms primary_metadata

end ProductionVifWire
