import ProductionWiredRootLinkProof

open Aeneas Aeneas.Std Result m_bus_parser

namespace ProductionWiredStd

theorem slice_fold : ProductionWiredChecksum.SliceFold := by
  intro callback combine behavior iter initial
  change TrustedRustStdModel.foldElements callback (iter.slice.val.drop iter.i) initial () = _
  generalize iter.slice.val.drop iter.i = remaining
  induction remaining generalizing initial with
  | nil => rfl
  | cons first tail ih =>
    simp [TrustedRustStdModel.foldElements, behavior, ih]

theorem from_wire (data : Slice U8) (strict : Bool) :
    ∃ decoded, (ProductionWired.predict data.val).agrees decoded ∧
      ProductionWiredRoot.parse strict data = ProductionWiredRoot.assembled strict decoded :=
  ProductionWiredRoot.from_wire data strict slice_fold rfl rfl

#print axioms slice_fold
#print axioms from_wire

end ProductionWiredStd
