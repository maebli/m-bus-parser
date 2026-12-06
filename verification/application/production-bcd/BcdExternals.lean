module
public import ProjectedBcd.Types
public import TrustedRustStdModel

@[expose] public section

open Aeneas Aeneas.Std Result

namespace m_bus_application_layer

def data_information.bcdSignedNumber (magnitude : U64) (sign : I32) : Float :=
  if magnitude.val = 0 then 0.0
  else magnitude.val.toUInt64.toFloat * sign.val.toInt64.toFloat

def data_information.proof_bcd_signed_number (magnitude : U64) (sign : I32) : Result F64 :=
  ok (data_information.bcdSignedNumber magnitude sign)

def data_information.proof_bcd_start : Result (F64 × F64) := ok (0.0, 1.0)

def data_information.bcdAccumulate (value weight : Float) (digit : Nat) : Float :=
  value + digit.toUInt8.toFloat * weight

def data_information.proof_bcd_accumulate (value weight : F64) (digit : U8) : Result (F64 × F64) :=
  ok (data_information.bcdAccumulate value weight digit.val, weight * 10.0)

def data_information.bcdFloatSign (value : Float) (sign : I32) : Float :=
  if value == 0.0 then 0.0 else value * sign.val.toInt64.toFloat

def data_information.proof_bcd_float_sign (value : F64) (sign : I32) : Result F64 :=
  ok (data_information.bcdFloatSign value sign)

def core.slice.Slice.first {T : Type _} (data : Slice T) : Result (Option T) :=
  ok data.val.head?

def core.intrinsics.assume (condition : Bool) : Result Unit :=
  TrustedRustStdModel.assume condition

end m_bus_application_layer
