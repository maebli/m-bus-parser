import ProductionSensorTableProof

open Aeneas Aeneas.Std Result WP
open m_bus_application_layer m_bus_application_layer.value_information

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace ProductionMainTimingRows

def assignments : List (U8 × ValueLabel × List (UnitName × Int)) :=
  [(0x30#8#uscalar, .StartOfTariff, []),
   (0x31#8#uscalar, .DurationOfTariff, [(.Minute, 1)]),
   (0x32#8#uscalar, .DurationOfTariff, [(.Hour, 1)]),
   (0x33#8#uscalar, .DurationOfTariff, [(.Day, 1)]),
   (0x34#8#uscalar, .PeriodOfTariff, [(.Second, 1)]),
   (0x35#8#uscalar, .PeriodOfTariff, [(.Minute, 1)]),
   (0x36#8#uscalar, .PeriodOfTariff, [(.Hour, 1)]),
   (0x37#8#uscalar, .PeriodOfTariff, [(.Day, 1)]),
   (0x38#8#uscalar, .PeriodOfTariff, [(.Month, 1)]),
   (0x39#8#uscalar, .PeriodOfTariff, [(.Year, 1)]),
   (0x3B#8#uscalar, .DataContainerForWmbusProtocol, []),
   (0x3C#8#uscalar, .PeriodOfNormalDataTransmission, [(.Second, 1)]),
   (0x3D#8#uscalar, .PeriodOfNormalDataTransmission, [(.Minute, 1)]),
   (0x3E#8#uscalar, .PeriodOfNormalDataTransmission, [(.Hour, 1)]),
   (0x3F#8#uscalar, .PeriodOfNormalDataTransmission, [(.Day, 1)]),
   (0x65#8#uscalar, .TimePointOfDayChange, []),
   (0x6F#8#uscalar, .OperatingTimeBattery, [(.Year, 1)])]

theorem main_timing_row (first code : U8) (second : Option U8) (label : ValueLabel)
    (units : List (UnitName × Int)) (masked : first.val % 128 = code.val)
    (row : (code, label, units) ∈ assignments) :
    proof_main_head (some first) second ⦃ result =>
      match result with
      | .Ok info => ProductionSensorTable.Agrees (label, units, 0) info
      | .Err _ => False ⦄ := by
  have firstBits : first &&& 127#u8 = code := by
    apply UScalar.eq_of_val_eq
    change first.val &&& (2 ^ 7 - 1) = code.val
    rw [Nat.and_two_pow_sub_one_eq_mod, masked]
  have lastBits : first &&& 3#u8 = code &&& 3#u8 := by
    apply UScalar.eq_of_val_eq
    change first.val &&& (2 ^ 2 - 1) = code.val &&& (2 ^ 2 - 1)
    simp only [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have low31 : (49#8#uscalar : U8) &&& 3#u8 = (1#8#uscalar : U8) := rfl
  have low32 : (50#8#uscalar : U8) &&& 3#u8 = (2#8#uscalar : U8) := rfl
  have low33 : (51#8#uscalar : U8) &&& 3#u8 = (3#8#uscalar : U8) := rfl
  have low34 : (52#8#uscalar : U8) &&& 3#u8 = (0#8#uscalar : U8) := rfl
  have low35 : (53#8#uscalar : U8) &&& 3#u8 = (1#8#uscalar : U8) := rfl
  have low36 : (54#8#uscalar : U8) &&& 3#u8 = (2#8#uscalar : U8) := rfl
  have low37 : (55#8#uscalar : U8) &&& 3#u8 = (3#8#uscalar : U8) := rfl
  have low3c : (60#8#uscalar : U8) &&& 3#u8 = (0#8#uscalar : U8) := rfl
  have low3d : (61#8#uscalar : U8) &&& 3#u8 = (1#8#uscalar : U8) := rfl
  have low3e : (62#8#uscalar : U8) &&& 3#u8 = (2#8#uscalar : U8) := rfl
  have low3f : (63#8#uscalar : U8) &&& 3#u8 = (3#8#uscalar : U8) := rfl
  simp only [assignments, List.mem_cons, List.not_mem_nil, or_false] at row
  rcases row with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    cases h <;>
    simp +decide [proof_main_head, proof_main_head_1, proof_main_head_3, lift, bind_ok, firstBits,
      lastBits, low31, low32, low33, low34, low35, low36, low37,
      low3c, low3d, low3e, low3f, UScalar.lt_equiv, ProductionSensorTable.Agrees,
      Array.make, Array.val_to_slice, Std.Array.empty, VifInfo.EMPTY, spec_ok]

#print axioms main_timing_row

end ProductionMainTimingRows
