import ProductionApplicationEntry
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_application_layer

namespace ProductionResetSubcode

def subcodeFields : ApplicationResetSubcode → Option (Nat × U8)
  | .All b => some (0, b)
  | .UserData b => some (1, b)
  | .SimpleBilling b => some (2, b)
  | .EnhancedBilling b => some (3, b)
  | .MultiTariffBilling b => some (4, b)
  | .InstantaneousValues b => some (5, b)
  | .LoadManagementValues b => some (6, b)
  | .Reserved1 b => some (7, b)
  | .InstallationStartup b => some (8, b)
  | .Testing b => some (9, b)
  | .Calibration b => some (10, b)
  | .ConfigurationUpdates b => some (11, b)
  | .Manufacturing b => some (12, b)
  | .Development b => some (13, b)
  | .Selftest b => some (14, b)
  | .Reserved2 b => some (15, b)
  | .Unspecified => none

theorem subcode_exact (byte : U8) :
    ApplicationResetSubcode.from byte ⦃ result => subcodeFields result = some (byte.val / 16, byte) ⦄ := by
  have nonnegative : 0 ≤ (4#i32).val := by decide
  have shiftFits : 4 < UScalarTy.U8.numBits := by decide
  have shift : (4#i32).toNat = 4 := by decide
  simp only [ApplicationResetSubcode.from, HShiftRight.hShiftRight, UScalar.shiftRight_IScalar,
    nonnegative, UScalar.shiftRight, shift, shiftFits, ite_true, bind_ok]
  obtain ⟨⟨n⟩⟩ := byte
  change Fin 256 at n
  fin_cases n <;> exact (spec_ok _).2 rfl

#print axioms subcode_exact

end ProductionResetSubcode
