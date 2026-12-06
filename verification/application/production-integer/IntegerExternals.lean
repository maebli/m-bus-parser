module
public import ProductionInteger.Types

@[expose] public section

open Aeneas Aeneas.Std Result

namespace m_bus_application_layer

def core.num.I64.pow (base : I64) (exp : U32) : Result I64 :=
  IScalar.tryMk .I64 (base.val ^ exp.val)

namespace data_information

def proof_narrow_float (value : I64) : Result Float := ok value.val.toInt64.toFloat

def proof_float_zero : Result m_bus_application_layer.F64 := ok 0.0

def proof_wide_step (value : Float) (octet : U8) : Result Float :=
  ok (value * 256.0 + octet.val.toUInt8.toFloat)

def proof_wide_sign (magnitude : Float) (negative : Bool) : Result Float :=
  ok (if negative then -(magnitude + 1.0) else magnitude)

end data_information
end m_bus_application_layer
