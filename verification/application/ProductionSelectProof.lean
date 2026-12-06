import ProductionPublicDispatchProof

open Aeneas Aeneas.Std Result m_bus_application_layer m_bus_application_layer.m_bus_core
open ProductionApplicationEntry

namespace ProductionSelect

private theorem dispatch (data : Slice U8) (strict : Bool) (tail : List U8)
    (wire : data.val = 0x52#u8 :: tail) :
    UserDataBlock.parse data strict = UserDataBlock.proof_dispatch_select data := by
  rw [ProductionPublicDispatch.exact data strict]
  have selected : controlOutcome data 0x52#u8 = ok (.Ok .SelectSlave) := rfl
  simp [outcome, wire, selected, route]

theorem length_error (data : Slice U8) (strict : Bool) (tail : List U8)
    (wire : data.val = 0x52#u8 :: tail) (wrong : data.val.length ≠ 9) :
    UserDataBlock.parse data strict = ok (.Err (.InvalidDataLength 9#usize data.len)) := by
  rw [dispatch data strict tail wire]
  have different : data.len ≠ 9#usize := fun same => wrong (congrArg UScalar.val same)
  simp [UserDataBlock.proof_dispatch_select, core.array.TryFromSharedArraySlice.try_from, different]

theorem mask_exact (data : Slice U8) (strict : Bool) (a b c d m0 m1 version device : U8)
    (wire : data.val = [0x52#u8, a, b, c, d, m0, m1, version, device]) :
    UserDataBlock.parse data strict = ok (.Ok (.SelectSlave
      ⟨Array.make 4#usize [a, b, c, d], Array.make 2#usize [m0, m1], version, device⟩)) := by
  rw [dispatch data strict _ wire]
  have length : data.len = 9#usize := UScalar.eq_of_val_eq (by simp [Slice.len, wire])
  simp [UserDataBlock.proof_dispatch_select, core.array.TryFromSharedArraySlice.try_from,
    length, Array.index_usize, wire]

#print axioms length_error
#print axioms mask_exact

end ProductionSelect
