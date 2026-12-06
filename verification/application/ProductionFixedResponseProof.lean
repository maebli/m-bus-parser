import ProductionPublicDispatchProof
import ProductionLongIdentification
import ProductionShortTransportStatus

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.m_bus_core

namespace ProductionFixedResponse

def group (a b c d : U8) := Array.make 4#usize [a, b, c, d]

theorem sixteen (input : Slice U8) (a b c d e f g h i j k l m n o p : U8)
    (wire : input.val = [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p]) :
    ∃ (chunks : Slice (Array U8 4#usize)) (rest : Slice U8), m_bus_application_layer.core.slice.Slice.as_chunks 4#usize input = ok (chunks, rest) ∧
      chunks.val = [group a b c d, group e f g h, group i j k l, group m n o p] ∧ rest.val = [] := by
  unfold m_bus_application_layer.core.slice.Slice.as_chunks TrustedRustStdModel.sliceChunks
  simp only [show (4#usize).val = 4 by rfl, Nat.reduceEqDiff, ↓reduceDIte]
  simp [wire, List.ofFn_succ, group, Array.make]

def Supported (ci : U8) := ci = 0x73#u8 ∨ ci = 0x77#u8

private theorem dispatched (data : Slice U8) (strict : Bool) (ci : U8) (tail : List U8)
    (supported : Supported ci) (wire : data.val = ci :: tail) :
    UserDataBlock.parse data strict = UserDataBlock.proof_dispatch_fixed data ci := by
  have selected : ProductionApplicationEntry.controlOutcome data ci = ok (.Ok .ResponseWithFixedDataStructure) := by
    rcases supported with rfl | rfl <;> rfl
  have other : ci ≠ 0x90#u8 := by rcases supported with rfl | rfl <;> decide
  rw [ProductionPublicDispatch.exact]
  simp [ProductionApplicationEntry.outcome, wire, other, selected, ProductionApplicationEntry.route]

attribute [local simp] core.option.Option.ok_or core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame.from

theorem truncated (data : Slice U8) (strict : Bool) (ci : U8) (tail : List U8)
    (supported : Supported ci) (wire : data.val = ci :: tail) (small : data.val.length < 17) :
    UserDataBlock.parse data strict = ok (.Err .InsufficientData) := by
  rw [dispatched data strict ci tail supported wire]
  have outside : ¬ 17 ≤ data.val.length := Nat.not_le_of_lt small
  simp [UserDataBlock.proof_dispatch_fixed, core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, outside]

theorem oversized (data : Slice U8) (strict : Bool) (ci : U8) (tail : List U8)
    (supported : Supported ci) (wire : data.val = ci :: tail) (large : 17 < data.val.length) :
    UserDataBlock.parse data strict = ok (.Err (.InvalidDataLength 17#usize data.len)) := by
  rw [dispatched data strict ci tail supported wire]
  have inside : 17 ≤ data.val.length := Nat.le_of_lt large
  have different : data.val.length ≠ 17 := Nat.ne_of_gt large
  simp [UserDataBlock.proof_dispatch_fixed, core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, inside, different]

abbrev order := UserDataBlock.proof_dispatch_fixed.closure.Insts.CoreOpsFunctionFnTupleArrayU84ArrayU84.call

abbrev counter := UserDataBlock.proof_dispatch_fixed.closure_1.Insts.CoreOpsFunctionFnTupleArrayU84ResultCounterApplicationLayerError.call

noncomputable def resultFor (ci : U8) (id first second : Array U8 4#usize) (access status u0 u1 : U8) :
    Result ProductionApplicationEntry.Output := do
  let digits ← order ci id
  let ident ← IdentificationNumber.from_bcd_hex_digits digits
  match ident with
  | .Err error => ok (.Err error)
  | .Ok identifier =>
    let one ← counter (ci, status) first
    match one with
    | .Err error => ok (.Err error)
    | .Ok c1 =>
      let two ← counter (ci, status) second
      match two with
      | .Err error => ok (.Err error)
      | .Ok c2 => ok (.Ok (.FixedDataStructure identifier access status
          (core.num.U16.from_be_bytes (Array.make 2#usize [u0,u1])) c1 c2))

set_option maxHeartbeats 3000000 in
theorem exact_width (data : Slice U8) (strict : Bool) (ci a b c d access status u0 u1 i j k l m n o p : U8)
    (supported : Supported ci)
    (wire : data.val = [ci,a,b,c,d,access,status,u0,u1,i,j,k,l,m,n,o,p]) :
    UserDataBlock.parse data strict =
      resultFor ci (group a b c d) (group i j k l) (group m n o p) access status u0 u1 := by
  rw [dispatched data strict ci _ supported wire]
  let body := data.drop 1#usize
  have bodyBytes : body.val = [a,b,c,d,access,status,u0,u1,i,j,k,l,m,n,o,p] := by simp [body, Slice.drop, wire]
  have slice : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) data ⟨1#usize,17#usize⟩ =
      ok (some body) := by
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, wire, Slice.eq_iff,
      List.slice, bodyBytes]
  have length : data.len = 17#usize := UScalar.eq_of_val_eq (by simp [Slice.len, wire])
  obtain ⟨groups, rest, grouped, values, _⟩ := sixteen body a b c d access status u0 u1 i j k l m n o p bodyBytes
  have groupLength : groups.len = 4#usize := UScalar.eq_of_val_eq (by simp [Slice.len, values])
  have statusEq : _root_.m_bus_application_layer._.StatusField.from_bits_truncate status = ok status := by
    have law := OmsShortTransport.status_preserved status
    cases h : _root_.m_bus_application_layer._.StatusField.from_bits_truncate status <;> simp_all
  simp [UserDataBlock.proof_dispatch_fixed, slice, length, grouped,
    core.array.TryFromSharedArraySlice.try_from, groupLength, values, Array.index_usize, group, resultFor, lift, statusEq]
  congr 1
  funext digits
  congr 1
  funext decoded
  cases decoded <;> simp
  congr 1
  funext first
  cases first <;> simp
  congr 1
  funext second
  cases second <;> simp

#print axioms truncated
#print axioms oversized
#print axioms exact_width

end ProductionFixedResponse
