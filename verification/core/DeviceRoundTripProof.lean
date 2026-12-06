import Mode5Iv

open Aeneas Aeneas.Std Result WP m_bus_core

namespace DeviceCode

set_option maxHeartbeats 1000000 in
theorem round_trip (byte : U8) :
    DeviceType.Insts.CoreConvertFromU8.from byte
      ⦃ item => U8.Insts.CoreConvertFromDeviceType.from item = ok byte ⦄ := by
  unfold DeviceType.Insts.CoreConvertFromU8.from
  split <;> try (solve | apply (spec_ok _).2; rfl)
  repeat' first
    | (solve | apply (spec_ok _).2; rfl)
    | split

theorem decode_injective (left right : U8) (item : DeviceType)
    (lhs : DeviceType.Insts.CoreConvertFromU8.from left = ok item)
    (rhs : DeviceType.Insts.CoreConvertFromU8.from right = ok item) : left = right := by
  have leftCode := round_trip left
  have rightCode := round_trip right
  rw [lhs, spec_ok] at leftCode
  rw [rhs, spec_ok] at rightCode
  simpa using leftCode.symm.trans rightCode

#print axioms round_trip
#print axioms decode_injective

end DeviceCode
