import ProductionPrimaryVif

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.value_information

namespace ProductionPrimaryVif

private def rowSlice (entries : List α) : Slice α :=
  if bounded : entries.length ≤ Usize.max then Slice.from entries bounded
  else Slice.from [] (by simp)

private theorem rowSlice_val (entries : Slice α) : rowSlice entries.val = entries := by
  apply Slice.ext
  simp [rowSlice, Slice.property]

def rowInfo (metadata : List ValueLabel × List value_information.Unit × Int) : VifInfo :=
  let (labels, units, scale) := metadata
  ⟨rowSlice labels, rowSlice units, ⟨BitVec.ofInt System.Platform.numBits scale⟩, 0#isize⟩

theorem rowInfo_eq (info : VifInfo) (metadata : List ValueLabel × List value_information.Unit × Int)
    (fields : (info.labels.val, info.units.val, info.scale.val) = metadata)
    (offset : info.offset.val = 0) : info = rowInfo metadata := by
  rw [← fields]
  cases info with
  | mk labels units scale zero =>
    simp only [rowInfo, rowSlice_val]
    have z : zero = 0#isize := IScalar.eq_of_val_eq (by simpa using offset)
    cases scale with
    | mk bits => simp [z, Isize.BitVec_ofInt_val]

end ProductionPrimaryVif
