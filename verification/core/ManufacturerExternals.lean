module
public import ManufacturerDirect.Types

@[expose] public section

open Aeneas Aeneas.Std Result

namespace m_bus_application_layer

def core.char.methods.Char.is_ascii_uppercase (value : Char) : Result Bool :=
  ok (decide (65 ≤ value.toNat ∧ value.toNat ≤ 90))

def m_bus_core.proof_char_from_byte (value : U8) : Result Char :=
  ok (Char.ofNat value.val)

end m_bus_application_layer
