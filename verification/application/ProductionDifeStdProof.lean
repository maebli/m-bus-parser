import DibOnIterator
import ProductionDifeScanProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer

namespace ProductionHeaderStd

theorem split_exact (bytes : Slice α) :
    core.slice.Slice.split_first bytes = ok (bytes.val.head?.map fun first => (first, bytes.drop 1#usize)) := by
  have first : core.slice.Slice.first bytes = ok bytes.val.head? := rfl
  unfold core.slice.Slice.split_first
  rw [first]
  cases wire : bytes.val with
  | nil =>
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
      wire, Slice.length]
  | cons first tail =>
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
      wire]

theorem dife_count_exact : ProductionDib.CountLaw :=
  ProductionRecordScan.dife_count split_exact

end ProductionHeaderStd
