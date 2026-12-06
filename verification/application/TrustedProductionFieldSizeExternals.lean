module
public import TrustedRustStdModel

@[expose] public section

open Aeneas Aeneas.Std Result

namespace m_bus_application_layer

def core.slice.Slice.first {T : Type _} (input : Slice T) : Result (Option T) :=
  TrustedRustStdModel.sliceFirst input

def core.intrinsics.assume (condition : Bool) : Result Unit :=
  TrustedRustStdModel.assume condition

end m_bus_application_layer
