import ProductionAuthEntry

namespace ProductionAflSource

set_option linter.unusedSimpArgs false in
theorem flags (low high : BitVec 8) :
    let wire : BitVec 16 := high ++ low
    ((wire &&& 0xc1ff#16 ≠ 0) ↔ (low ≠ 0 ∨ high &&& 0xc1#8 ≠ 0)) ∧
    ((wire &&& 0xc1ff#16 = 1) ↔ (low = 1 ∧ high &&& 0xc1#8 = 0)) ∧
    ((wire &&& 0x2c00#16 = 0x2c00#16) ↔ high &&& 0x2c#8 = 0x2c#8) ∧
    ((wire &&& 0x0200#16 ≠ 0) ↔ high &&& 0x02#8 ≠ 0) ∧
    ((wire &&& 0x1000#16 ≠ 0) ↔ high &&& 0x10#8 ≠ 0) := by
  have halves (a b c d : BitVec 8) : a ++ b = c ++ d ↔ a = c ∧ b = d := by
    constructor
    · intro h
      exact ⟨by simpa only [BitVec.extractLsb'_append_eq_left] using congrArg (BitVec.extractLsb' 8 8) h,
        by simpa only [BitVec.extractLsb'_append_eq_right] using congrArg (BitVec.extractLsb' 0 8) h⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  change (((high ++ low) &&& (0xc1#8 ++ BitVec.allOnes 8) ≠ (0#8 ++ 0#8)) ↔ _) ∧
    ((((high ++ low) &&& (0xc1#8 ++ BitVec.allOnes 8)) = (0#8 ++ 1#8)) ↔ _) ∧
    ((((high ++ low) &&& (0x2c#8 ++ 0#8)) = (0x2c#8 ++ 0#8)) ↔ _) ∧
    ((((high ++ low) &&& (0x02#8 ++ 0#8)) ≠ (0#8 ++ 0#8)) ↔ _) ∧
    ((((high ++ low) &&& (0x10#8 ++ 0#8)) ≠ (0#8 ++ 0#8)) ↔ _)
  have zero (a b : BitVec 8) : a ++ b = 0#16 ↔ a = 0#8 ∧ b = 0#8 := halves a b 0#8 0#8
  simp only [BitVec.and_append, halves, BitVec.and_zero, BitVec.and_allOnes]
  by_cases lowZero : low = 0#8 <;> by_cases highZero : high &&& 0xc1#8 = 0 <;> simp_all [zero, and_comm]

#print axioms flags

end ProductionAflSource
