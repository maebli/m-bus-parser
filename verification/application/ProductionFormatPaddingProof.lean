import ProductionFormatHeaderInMessageProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer

namespace ProductionFormatMessage

private abbrev paddingPredicate :=
  compact.FormatFrame.parse.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool

private theorem padding_scan (rest : List U8) (iter : core.slice.iter.Iter U8) :
    TrustedRustStdModel.anyElements paddingPredicate rest iter ()
      ⦃ pair => pair.1 = rest.any (fun byte => byte != 0x2F#u8) ⦄ := by
  induction rest generalizing iter with
  | nil => simp [TrustedRustStdModel.anyElements, spec_ok]
  | cons byte rest ih =>
    simp only [TrustedRustStdModel.anyElements, paddingPredicate, ProductionFormatFrame.padding_byte,
      bind_ok, List.any_cons]
    by_cases filler : byte = 0x2F#u8
    · simpa [filler] using ih {iter with i := iter.i + 1}
    · simp [filler, spec_ok]

theorem padding_exact : ProductionFormatFrame.PaddingLaw := by
  intro bytes
  exact padding_scan bytes.val ⟨bytes, 0⟩

end ProductionFormatMessage
