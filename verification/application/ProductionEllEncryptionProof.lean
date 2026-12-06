import ProjectedWirelessRoot

open Aeneas Aeneas.Std Result WP m_bus_parser m_bus_parser.m_bus_application_layer.extended_link_layer

namespace RootRecordSelection

private theorem top_bits (a b c d : BitVec 8) :
    ((BitVec.fromLEBytes [a, b, c, d] >>> 29) != 0) = ((d >>> 5) != 0) := by
  have bit (i : Nat) (small : i < 3) :
      (BitVec.fromLEBytes [a,b,c,d]).getLsbD (29 + i) = d.getLsbD (5 + i) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      simp [BitVec.fromLEBytes]
  have zeros : (BitVec.fromLEBytes [a,b,c,d] >>> 29) = 0 ↔ (d >>> 5) = 0 := by
    simp only [BitVec.eq_of_getLsbD_eq_iff, BitVec.getLsbD_ushiftRight]
    constructor
    · intro zero index bound
      by_cases inside : index < 3
      · simpa [bit index inside] using zero index (by change index < 32; omega)
      · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
        simp
    · intro zero index bound
      by_cases inside : index < 3
      · simpa [bit index inside] using zero index (by omega)
      · rw [BitVec.getLsbD_of_ge _ _ (by change 32 ≤ _; omega)]
        simp
  apply Bool.eq_iff_iff.mpr
  simpa only [bne_iff_ne] using not_congr zeros

def ellEncrypted (ell : ExtendedLinkLayer) : Bool :=
  match ell.encryption with
  | none => false
  | some fields => (fields.session_number.val[3]!.bv >>> 5) != 0

theorem ell_exact (ell : ExtendedLinkLayer) : ell.is_encrypted = ok (ellEncrypted ell) := by
  unfold ExtendedLinkLayer.is_encrypted ellEncrypted
  cases ell.encryption with
  | none => rfl
  | some fields =>
    obtain ⟨⟨bytes⟩, crc⟩ := fields
    cases bytes with | cons a bytes =>
      cases bytes with | cons b bytes =>
        cases bytes with | cons c bytes =>
          cases bytes with | cons d bytes =>
            cases bytes
            let word : U32 := ⟨BitVec.fromLEBytes [a.bv, b.bv, c.bv, d.bv]⟩
            simp only [lift, bind_ok]
            change (do let shifted ← word >>> 29#i32; ok (shifted != 0#u32)) = ok ((d.bv >>> 5) != 0)
            have check : (do let shifted ← word >>> 29#i32; ok (shifted != 0#u32)) ⦃ value => value = ((d.bv >>> 5) != 0) ⦄ := by
              step as ⟨shifted, _, bits⟩
              change (shifted.bv != 0) = ((d.bv >>> 5) != 0)
              calc
                _ = ((word.bv >>> 29) != (0 : BitVec 32)) := congrArg (fun v : BitVec 32 => v != 0) bits
                _ = _ := top_bits a.bv b.bv c.bv d.bv
            cases h : word >>> 29#i32 with
            | div => simp [h] at check
            | vis _ _ => simp [h] at check
            | ret shifted => simpa [h] using check

#print axioms ell_exact
end RootRecordSelection
