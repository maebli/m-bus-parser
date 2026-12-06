import ApplicationEntry
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_application_layer.m_bus_core
open m_bus_application_layer.m_bus_core.authentication

namespace AflControlsProof

private theorem reservedMask (high : BitVec 8) :
    (high &&& 193#8 = 0#8) ↔
      high.getLsbD 0 = false ∧ high.getLsbD 6 = false ∧ high.getLsbD 7 = false := by
  rw [BitVec.eq_of_getLsbD_eq_iff]
  constructor
  · intro h
    exact ⟨by simpa using h 0 (by decide), by simpa using h 6 (by decide),
      by simpa using h 7 (by decide)⟩
  · rintro ⟨h0, h6, h7⟩ i bound
    let j : Fin 8 := ⟨i, bound⟩
    change _ = _
    change (_ : BitVec 8).getLsbD j.val = (_ : BitVec 8).getLsbD j.val
    generalize j = k
    fin_cases k <;> simp_all

private theorem requiredMask (high : BitVec 8) :
    (high &&& 44#8 = 44#8) ↔
      high.getLsbD 2 = true ∧ high.getLsbD 3 = true ∧ high.getLsbD 5 = true := by
  rw [BitVec.eq_of_getLsbD_eq_iff]
  constructor
  · intro h
    exact ⟨by simpa using h 2 (by decide), by simpa using h 3 (by decide),
      by simpa using h 5 (by decide)⟩
  · rintro ⟨h2, h3, h5⟩ i bound
    let j : Fin 8 := ⟨i, bound⟩
    change _ = _
    change (_ : BitVec 8).getLsbD j.val = (_ : BitVec 8).getLsbD j.val
    generalize j = k
    fin_cases k <;> simp_all

private theorem singleBit (byte : BitVec 8) (i : Fin 8)
    : (byte &&& (1#8 <<< i.val) = 0#8) ↔ byte.getLsbD i.val = false := by
  rw [BitVec.eq_of_getLsbD_eq_iff]
  have mask (j : Fin 8) : (1#8 <<< i.val).getLsbD j.val = (i == j) := by
    fin_cases i <;> fin_cases j <;> decide
  constructor
  · intro h
    simpa [BitVec.getLsbD_and, mask i] using h i.val i.isLt
  · intro h j bound
    let k : Fin 8 := ⟨j, bound⟩
    change (_ : BitVec 8).getLsbD k.val = (0#8).getLsbD k.val
    simp only [BitVec.getLsbD_and, mask, BitVec.getLsbD_zero]
    by_cases eq : i = k
    · rw [← eq]
      simpa using h
    · simp [eq]

def expected (low high control : BitVec 8) :
    core.result.Result AuthenticationControls ApplicationLayerError :=
  if low ≠ 0 ∨ high.getLsbD 0 ∨ high.getLsbD 6 ∨ high.getLsbD 7 then
    .Err (.InvalidPayload (toStr "fragmented or reserved AFL control"))
  else if !(high.getLsbD 2 && high.getLsbD 3 && high.getLsbD 5) ||
      control.getLsbD 7 || !control.getLsbD 5 ||
      high.getLsbD 1 != control.getLsbD 4 ||
      high.getLsbD 4 != control.getLsbD 6 then
    .Err (.InvalidPayload (toStr "AFL authentication fields"))
  else
    .Ok ⟨high.getLsbD 1, high.getLsbD 4⟩

private theorem scalarEq (x y : U8) : x = y ↔ x.bv = y.bv :=
  ⟨congrArg UScalar.bv, fun h => by cases x; cases y; congr⟩

private theorem flag (byte : U8) (i : Fin 8) :
    (byte &&& (⟨1#8 <<< i.val⟩ : U8) != 0#u8) = byte.bv.getLsbD i.val := by
  have h := singleBit byte.bv i
  cases eq : byte.bv.getLsbD i.val <;> simp_all [scalarEq]

theorem parse_correct (low high control : U8) :
    AuthenticationControls.parse low high control ⦃ result =>
      result = expected low.bv high.bv control.bv ⦄ := by
  have key := flag high 1
  have length := flag high 4
  have controlKey := flag control 4
  have controlLength := flag control 6
  change (high &&& 2#u8 != 0#u8) = _ at key
  change (high &&& 16#u8 != 0#u8) = _ at length
  change (control &&& 16#u8 != 0#u8) = _ at controlKey
  change (control &&& 64#u8 != 0#u8) = _ at controlLength
  have count : (control.bv &&& 32#8 = 0#8) ↔ control.bv.getLsbD 5 = false :=
    singleBit control.bv 5
  have reserved : (control.bv &&& 128#8 = 0#8) ↔ control.bv.getLsbD 7 = false :=
    singleBit control.bv 7
  simp only [AuthenticationControls.parse, lift]
  simp [expected, scalarEq, reservedMask, requiredMask, count, reserved]
  split_ifs <;> simp_all [spec_ok]


def expectedMacLength (authenticationType : Nat) :
    core.result.Result Usize ApplicationLayerError :=
  match authenticationType with
  | 5 => .Ok 8#usize
  | 6 => .Ok 12#usize
  | 7 => .Ok 16#usize
  | _ => .Err (.InvalidPayload (toStr "AFL authentication type"))

private def typeByte (n : Fin 16) : U8 :=
  ⟨⟨n.val, by have := n.isLt; change n.val < 256; omega⟩⟩

theorem mac_length_correct (control : U8) :
    AuthenticationControls.mac_length control ⦃ result =>
      result = expectedMacLength (control.val % 16) ⦄ := by
  simp [AuthenticationControls.mac_length, lift]
  generalize h : control &&& 15#u8 = masked
  have value : masked.val = control.val % 16 := by
    rw [← h]
    simpa using Nat.and_two_pow_sub_one_eq_mod control.val 4
  rw [← value]
  let index : Fin 16 := ⟨masked.val, by omega⟩
  have eq : masked = typeByte index := rfl
  rw [eq]
  generalize index = n
  fin_cases n <;> exact (spec_ok _).2 rfl

#print axioms parse_correct
#print axioms mac_length_correct

end AflControlsProof
