import FixedDataCompleteProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.m_bus_core

namespace FixedDataEntry

theorem truncated_compatible (model : IteratorContract) (data : Slice U8) (ci : U8)
    (tail : List U8) (legacy : ci = 0x73#u8 ∨ ci = 0x77#u8)
    (wire : data.val = ci :: tail) (short : tail.length < 4) :
    parse_application_layer data ⦃ result => result = .Err .InsufficientData ⦄ :=
  truncated_identification model data false ci tail legacy wire short

theorem truncated_strict (model : IteratorContract) (data : Slice U8) (ci : U8)
    (tail : List U8) (legacy : ci = 0x73#u8 ∨ ci = 0x77#u8)
    (wire : data.val = ci :: tail) (short : tail.length < 4) :
    parse_application_layer_strict_afl data ⦃ result => result = .Err .InsufficientData ⦄ :=
  truncated_identification model data true ci tail legacy wire short

theorem invalid_compatible (model : IteratorContract) (data : Slice U8)
    (ci a b c d : U8) (rest : List U8) (accumulator : Nat)
    (legacy : ci = 0x73#u8 ∨ ci = 0x77#u8) (wire : data.val = ci :: a :: b :: c :: d :: rest)
    (invalid : MeterIdentification.decimalValue 0 [d, c, b, a] = .error accumulator) :
    parse_application_layer data ⦃ result =>
      ∃ partialNumber : U32, partialNumber.val = accumulator ∧
        result = .Err (.IdentificationNumberError (Array.make 4#usize [a, b, c, d]) partialNumber) ⦄ :=
  invalid_identification model data false ci a b c d rest accumulator legacy wire invalid

theorem invalid_strict (model : IteratorContract) (data : Slice U8)
    (ci a b c d : U8) (rest : List U8) (accumulator : Nat)
    (legacy : ci = 0x73#u8 ∨ ci = 0x77#u8) (wire : data.val = ci :: a :: b :: c :: d :: rest)
    (invalid : MeterIdentification.decimalValue 0 [d, c, b, a] = .error accumulator) :
    parse_application_layer_strict_afl data ⦃ result =>
      ∃ partialNumber : U32, partialNumber.val = accumulator ∧
        result = .Err (.IdentificationNumberError (Array.make 4#usize [a, b, c, d]) partialNumber) ⦄ :=
  invalid_identification model data true ci a b c d rest accumulator legacy wire invalid

theorem complete_compatible (model : IteratorContract) (data : Slice U8) (ci : U8)
    (tail : List U8) (legacy : ci = 0x73#u8 ∨ ci = 0x77#u8) (wire : data.val = ci :: tail) :
    parse_application_layer data ⦃ agrees (expected tail) ⦄ :=
  complete model data false ci tail legacy wire

theorem complete_strict (model : IteratorContract) (data : Slice U8) (ci : U8)
    (tail : List U8) (legacy : ci = 0x73#u8 ∨ ci = 0x77#u8) (wire : data.val = ci :: tail) :
    parse_application_layer_strict_afl data ⦃ agrees (expected tail) ⦄ :=
  complete model data true ci tail legacy wire

end FixedDataEntry
