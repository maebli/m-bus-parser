import LongTransportEntryProof

open Aeneas Aeneas.Std m_bus_application_layer

namespace OmsLongTransport

theorem public_long_dispatch (input : Slice U8) (ci : LegacyControl) (payload : List U8)
    (wire : input.val = ci.byte :: payload) :
    parse_application_layer input = parse_long_user_data ci.controlInformation ci.byte input ∧
    parse_application_layer_strict_afl input = parse_long_user_data ci.controlInformation ci.byte input :=
  ⟨long_dispatch input ci payload false wire, long_dispatch input ci payload true wire⟩

#print axioms public_long_dispatch

end OmsLongTransport
