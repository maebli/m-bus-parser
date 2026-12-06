import ApplicationControlCode

open Aeneas Aeneas.Std Result WP m_bus_application_layer

namespace ApplicationCompatibility

set_option maxHeartbeats 6000000 in
theorem unchanged_without_afl_or_nested_ell (data : Slice U8)
    (direct : ∀ byte tail, data.val = byte :: tail →
      byte ≠ 0x90#u8 ∧ byte ≠ 0x8c#u8 ∧ byte ≠ 0x8e#u8) :
    parse_application_layer_strict_afl data =
      UserDataBlock.Insts.CoreConvertTryFromSharedASliceU8ApplicationLayerError.try_from data := by
  unfold parse_application_layer_strict_afl
    UserDataBlock.Insts.CoreConvertTryFromSharedASliceU8ApplicationLayerError.try_from UserDataBlock.parse
  cases wire : data.val with
  | nil => simp [core.slice.Slice.is_empty, wire]
  | cons byte tail =>
    obtain ⟨noAfl, noFirst, noThird⟩ := direct byte tail wire
    simp [core.slice.Slice.is_empty, Slice.index_usize, wire, noAfl]
    rw [TransportDirection.decode_correct]
    have permitted : TransportDirection.decode byte ≠ .Ok .ExtendedLinkLayerI ∧
        TransportDirection.decode byte ≠ .Ok .ExtendedLinkLayerIII := by
      obtain ⟨⟨n⟩⟩ := byte
      change Fin 256 at n
      fin_cases n <;> first
        | exact (noFirst rfl).elim
        | exact (noThird rfl).elim
        | (constructor <;> intro eq <;> cases eq)
    cases conversion : TransportDirection.decode byte with
    | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch]
    | Ok control =>
      simp only [conversion] at permitted
      cases control <;> first
        | (solve | simp [core.result.Result.Insts.CoreOpsTry.branch])
        | exact (permitted.1 rfl).elim
        | exact (permitted.2 rfl).elim

#print axioms unchanged_without_afl_or_nested_ell

end ApplicationCompatibility
