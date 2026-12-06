import ApplicationEntry
import WireBytes

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.extended_link_layer

namespace ExtendedLinkProof

private def word (low high : U8) : U16 :=
  U16.ofNatCore (low.val + 256 * high.val) (by
    have h : low.val < 256 := by scalar_tac
    have h' : high.val < 256 := by scalar_tac
    change low.val + 256 * high.val < 65536
    omega)

def expected (format : EllFormat) (wire : List U8) :
    core.result.Result (ExtendedLinkLayer × Usize) m_bus_application_layer.m_bus_core.ApplicationLayerError :=
  match format, wire with
  | .FormatI, cc :: access :: _ => .Ok (⟨cc, access, none, none⟩, 2#usize)
  | .FormatII, cc :: access :: s0 :: s1 :: s2 :: s3 :: low :: high :: _ =>
    .Ok (⟨cc, access, none, some ⟨Array.make 4#usize [s0, s1, s2, s3], word low high⟩⟩, 8#usize)
  | .FormatIII, cc :: access :: low :: high :: a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: _ =>
    .Ok (⟨cc, access, some ⟨word low high, Array.make 6#usize [a0, a1, a2, a3, a4, a5]⟩, none⟩, 10#usize)
  | _, _ => .Err .InsufficientData

private theorem readWord (low high : U8) :
    lift (core.num.U16.from_le_bytes (Array.make 2#usize [low, high])) ⦃ value => value = word low high ⦄ := by
  apply spec_mono (WireBytes.littleEndianWord low high)
  intro value eqn
  exact UScalar.eq_of_val_eq eqn

theorem parse_correct (data : Slice U8) (format : EllFormat) :
    ExtendedLinkLayer.parse data format ⦃ result => result = expected format data.val ⦄ := by
  cases format with
  | FormatI =>
    rcases wire : data.val with _ | ⟨cc, _ | ⟨access, tail⟩⟩
    all_goals simp [ExtendedLinkLayer.parse, ExtendedLinkLayer.parse_format_i, Slice.index_usize, wire, expected, spec_ok]
  | FormatII =>
    rcases wire : data.val with _ | ⟨cc, _ | ⟨access, _ | ⟨s0, _ | ⟨s1, _ |
      ⟨s2, _ | ⟨s3, _ | ⟨low, _ | ⟨high, tail⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals simp [ExtendedLinkLayer.parse, ExtendedLinkLayer.parse_format_ii, Slice.index_usize, wire, expected, spec_ok]
    apply spec_bind (readWord low high)
    rintro _ rfl
    exact (spec_ok _).2 rfl
  | FormatIII =>
    rcases wire : data.val with _ | ⟨cc, _ | ⟨access, _ | ⟨low, _ | ⟨high, _ |
      ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, tail⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals simp [ExtendedLinkLayer.parse, ExtendedLinkLayer.parse_format_iii, Slice.index_usize, wire, expected, spec_ok]
    apply spec_bind (readWord low high)
    rintro _ rfl
    exact (spec_ok _).2 rfl

theorem consumed_in_bounds (data : Slice U8) (format : EllFormat) :
    ExtendedLinkLayer.parse data format ⦃ result =>
      match result with
      | .Ok (_, consumed) => consumed.val ≤ data.val.length
      | .Err _ => True ⦄ := by
  apply spec_mono (parse_correct data format)
  rintro _ rfl
  generalize data.val = bytes
  unfold expected
  split
  · rename_i decoded
    split at decoded <;> cases decoded <;> simp
  · trivial

theorem consumed_expected_in_bounds (format : EllFormat) (bytes : List U8)
    (result : ExtendedLinkLayer × Usize)
    (decoded : expected format bytes = .Ok result) : result.2.val ≤ bytes.length := by
  unfold expected at decoded
  split at decoded
  all_goals cases decoded
  all_goals simp

theorem parse_exact (data : Slice U8) (format : EllFormat) :
    ExtendedLinkLayer.parse data format = ok (expected format data.val) := by
  generalize evaluated : ExtendedLinkLayer.parse data format = result
  have checked := parse_correct data format
  rw [evaluated] at checked
  cases result using Result.cases <;> simp_all

#print axioms consumed_in_bounds
#print axioms parse_correct
#print axioms parse_exact
#print axioms consumed_expected_in_bounds

theorem nested_payload_length (bytes : List U8) (ci : U8) (third : Bool)
    (ell : ExtendedLinkLayer) (count : Usize)
    (decoded : expected (if third then .FormatIII else .FormatI) bytes = .Ok (ell, count)) :
    (bytes.drop count.val).length + (if third then 11 else 3) = (ci :: bytes).length := by
  have bound := consumed_expected_in_bounds _ _ _ decoded
  have size : count.val = (if third then 10 else 2) := by
    cases third <;> simp only [Bool.false_eq_true, ↓reduceIte, expected] at decoded ⊢
    all_goals split at decoded <;> cases decoded <;> first | rfl | contradiction
  cases third <;> simp_all

#print axioms nested_payload_length

end ExtendedLinkProof
