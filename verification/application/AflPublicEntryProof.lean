import AflApplicationProof

open Aeneas Aeneas.Std Result m_bus_application_layer m_bus_application_layer.m_bus_core

namespace ApplicationEntry

theorem public_afl_header_error (data : Slice U8) (tail : List U8)
    (wire : data.val = 0x90#u8 :: tail) (error : ApplicationLayerError)
    (decoded : AflHeaderProof.expected data.val = .Err error) :
    parse_application_layer data = ok (.Err error) ∧
      parse_application_layer_strict_afl data = ok (.Err error) :=
  ⟨compatible_afl_header_error data tail wire error decoded,
    strict_afl_preserves_compatible_header_error data tail wire error decoded⟩

#print axioms public_afl_header_error

end ApplicationEntry
