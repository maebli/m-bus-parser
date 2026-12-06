import ProductionFixedIntegerProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data
open ProductionNarrowInteger

namespace ProductionIntegerPublic

def binaryWidth (byte : U8) : Nat :=
  if byte.val ≤ 239 then byte.val - 224
  else if byte.val ≤ 244 then 4 * (byte.val - 236)
  else if byte.val = 245 then 48 else 64

private theorem castWidth (n : U8) : (UScalar.cast .Usize n).val = n.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  have h : n.val < 256 := by scalar_tac
  change n.val < 2 ^ System.Platform.numBits
  rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> omega

theorem variable_ordered (input : Slice U8) (order : Bool) (byte : U8)
    (post : Nat → Outcome → Prop)
    (body : ∀ width : Usize, width.val ≤ 64 →
      DataFieldCoding.proof_variable_integer input width order ⦃ post width.val ⦄)
    (head : input.val.head? = some byte) (low : 224 ≤ byte.val) (high : byte.val ≤ 246) :
    DataFieldCoding.parse_with_order .VariableLength input order
      ⦃ post (binaryWidth byte) ⦄ := by
  have lower : 0#u8 ≤ byte := by scalar_tac
  have numeric : ¬ byte ≤ 191#u8 := by change ¬ byte.val ≤ 191; omega
  have a : 192#u8 ≤ byte := by change 192 ≤ byte.val; omega
  have b : ¬ byte ≤ 201#u8 := by change ¬ byte.val ≤ 201; omega
  have c : 208#u8 ≤ byte := by change 208 ≤ byte.val; omega
  have d : ¬ byte ≤ 217#u8 := by change ¬ byte.val ≤ 217; omega
  have e : 224#u8 ≤ byte := low
  simp only [DataFieldCoding.parse_with_order, m_bus_application_layer.core.slice.Slice.first,
    head, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    lower, numeric, a, b, c, d, e, ↓reduceIte]
  by_cases narrow : byte ≤ 239#u8
  · have hn : byte.val ≤ 239 := narrow
    simp only [narrow, binaryWidth, hn, ↓reduceIte]
    step as ⟨width, size⟩
    change width.val = byte.val - 224 at size
    simp only [lift, bind_ok]
    simpa only [castWidth, size] using body (UScalar.cast .Usize width) (by
      rw [castWidth, size]; omega)
  · have hn : ¬ byte.val ≤ 239 := narrow
    have next : 240#u8 ≤ byte := by change 240 ≤ byte.val; omega
    simp only [narrow, binaryWidth, hn, next, ↓reduceIte]
    by_cases scaled : byte ≤ 244#u8
    · have hs : byte.val ≤ 244 := scaled
      simp only [scaled, hs, ↓reduceIte]
      step as ⟨units, unitsEq⟩
      change units.val = byte.val - 236 at unitsEq
      simp only [lift, bind_ok]
      step as ⟨width, size⟩
      have total : width.val = 4 * (byte.val - 236) := by simpa [castWidth, unitsEq] using size
      simpa only [total] using body width (by omega)
    · have hs : ¬ byte.val ≤ 244 := scaled
      have exactByte : byte = 245#u8 ∨ byte = 246#u8 := by
        rcases (show byte.val = 245 ∨ byte.val = 246 by omega) with h | h
        · left; exact UScalar.eq_of_val_eq h
        · right; exact UScalar.eq_of_val_eq h
      simp only [scaled, hs, ↓reduceIte]
      rcases exactByte with rfl | rfl
      · exact body 48#usize (by scalar_tac)
      · exact body 64#usize (by scalar_tac)

end ProductionIntegerPublic
