import ProductionWirelessEnvelopeReturnProof
import MessageClosureOnWireless
import ProductionWirelessNestedEllProof

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer application_message
open ProductionWirelessEnvelopeReturn ProductionWiredEnvelopeReturn ProductionMessageClosure

namespace ProductionWirelessAllReturn

theorem public_raw (wire : Slice U8) (strict : Bool) :
    Returns (if strict then ProductionWirelessDispatch.strict wire else ProductionWirelessDispatch.legacy wire) :=
  raw_of_messages message_returns wire strict

theorem public_crc_free (wire : Slice U8) :
    Returns (ProductionWirelessDispatch.crcFree wire) :=
  crc_free_of_messages message_returns wire

theorem public_normalized (wire buffer : Slice U8) (strict : Bool) :
    Returns (ProductionWirelessWireApplication.normalizedApplication wire buffer strict) :=
  normalized_of_messages message_returns wire buffer strict

theorem nested_ell_trace (frame : wireless_mbus_link_layer.WirelessFrame) (strict third : Bool)
    (tail : List U8) (bytes : frame.data.val = ProductionWiredNestedEll.ci third :: tail)
    (notEllOnly : ProductionWirelessDispatch.ellOnly frame.control_field frame.data.val = none) :
    ∃ value, ProductionWiredNestedEll.Trace strict frame.data value ∧
      ProductionWirelessNestedEll.packet frame strict (.firstOrThird third tail bytes) =
        ok (if strict then ProductionWirelessDispatch.require (ProductionWirelessDispatch.packetOf frame value)
          else .Ok (ProductionWirelessDispatch.packetOf frame value)) :=
  ProductionWirelessNestedEll.nested_trace_exists (application_of_messages message_returns)
    frame strict third tail bytes notEllOnly

#print axioms nested_ell_trace

#print axioms public_raw
#print axioms public_crc_free
#print axioms public_normalized

end ProductionWirelessAllReturn
