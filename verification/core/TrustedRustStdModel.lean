module
public import Aeneas

@[expose] public section

open Aeneas Aeneas.Std Result

namespace TrustedRustStdModel

def asciiReverseScan : List U8 → Bool
  | [] => true
  | byte :: tail => if byte.val ≤ 127 then asciiReverseScan tail else false

private theorem ascii_reverse_scan_exact (bytes : List U8) :
    asciiReverseScan bytes = (bytes.all fun byte => decide (byte.val < 128)) := by
  induction bytes with
  | nil => rfl
  | cons byte tail ih =>
    by_cases check : byte.val ≤ 127
    · have ascii : byte.val < 128 := by omega
      simp [asciiReverseScan, check, ascii, ih]
    · have ascii : ¬ byte.val < 128 := by omega
      simp [asciiReverseScan, check, ascii]

def sliceAsciiScalar (slice : Slice U8) : Result Bool :=
  ok (asciiReverseScan slice.val.reverse)

theorem slice_ascii_exact (slice : Slice U8) :
    sliceAsciiScalar slice = ok (slice.val.all fun byte => decide (byte.val < 128)) := by
  simp [sliceAsciiScalar, ascii_reverse_scan_exact]

def OptimizedAsciiRefinesScalar (implementation : Slice U8 → Result Bool) : Prop :=
  ∀ slice, implementation slice = sliceAsciiScalar slice

theorem optimized_ascii_exact (implementation : Slice U8 → Result Bool)
    (refines : OptimizedAsciiRefinesScalar implementation) (slice : Slice U8) :
    implementation slice = ok (slice.val.all fun byte => decide (byte.val < 128)) :=
  (refines slice).trans (slice_ascii_exact slice)

def sliceFirst {T : Type _} (slice : Slice T) : Result (Option T) :=
  ok slice.val.head?

def sliceNth {T : Type _} (iter : core.slice.iter.Iter T) (skip : Usize) :
    Result (Option T × core.slice.iter.Iter T) :=
  let index := iter.i + skip.val
  match iter.slice.val[index]? with
  | none => ok (none, { iter with i := iter.slice.val.length })
  | some value => ok (some value, { iter with i := index + 1 })

def sliceChunks {T : Type _} (width : Usize) (data : Slice T) :
    Result (Slice (Array T width) × Slice T) := by
  classical
  if width.val = 0 then exact fail .panic
  else
    let count := data.val.length / width.val
    have fit : count * width.val ≤ data.val.length := Nat.div_mul_le_self _ _
    let chunk (i : Fin count) : Array T width :=
      Array.make width ((data.val.drop (i.val * width.val)).take width.val) (by
        have bound := Nat.mul_le_mul_right width.val i.isLt
        rw [Nat.succ_mul] at bound
        simp only [List.length_take, List.length_drop]
        omega)
    exact ok (Slice.from (List.ofFn chunk) (by
      simp only [List.length_ofFn]
      exact (Nat.div_le_self _ _).trans data.property),
      Slice.from (data.val.drop (count * width.val)) (by simp; scalar_tac))

def sliceSplitLastChunk {T : Type _} (width : Usize) (data : Slice T) :
    Result (Option (Slice T × Array T width)) :=
  if fits : width.val ≤ data.val.length then
    let offset := data.val.length - width.val
    ok (some (Slice.from (data.val.take offset) (by have := data.property; simp only [List.length_take]; omega),
      Array.make width (data.val.drop offset) (by simp [offset]; omega)))
  else ok none

def sliceLast {T : Type _} (slice : Slice T) : Result (Option T) :=
  ok slice.val.getLast?

def foldElements (f : core.ops.function.FnMut F (B × T) B) (elements : List T)
    (initial : B) (state : F) : Result B := do
  match elements with
  | [] => ok initial
  | value :: rest =>
    let (next, state') ← f.call_mut state (initial, value)
    foldElements f rest next state'

def sliceFold (f : core.ops.function.FnMut F (B × T) B) (iter : core.slice.iter.Iter T)
    (initial : B) (state : F) : Result B :=
  foldElements f (iter.slice.val.drop iter.i) initial state

def anyElements (f : core.ops.function.FnMut F T Bool) (rest : List T)
    (iter : core.slice.iter.Iter T) (state : F) : Result (Bool × core.slice.iter.Iter T) := do
  match rest with
  | [] => ok (false, iter)
  | byte :: tail =>
    let (matched, nextState) ← f.call_mut state byte
    let next := {iter with i := iter.i + 1}
    if matched then ok (true, next) else anyElements f tail next nextState

def sliceAny (f : core.ops.function.FnMut F T Bool) (iter : core.slice.iter.Iter T)
    (state : F) : Result (Bool × core.slice.iter.Iter T) :=
  anyElements f (iter.slice.val.drop iter.i) iter state

theorem sliceAny_step (f : core.ops.function.FnMut F T Bool) (iter : core.slice.iter.Iter T)
    (state : F) :
    sliceAny f iter state = (do
      let (value, next) ← core.slice.iter.IteratorSliceIter.next iter
      match value with
      | none => ok (false, next)
      | some byte =>
        let (found, nextState) ← f.call_mut state byte
        if found then ok (true, next) else sliceAny f next nextState) := by
  by_cases more : iter.i < iter.slice.val.length
  · unfold sliceAny core.slice.iter.IteratorSliceIter.next
    rw [List.drop_eq_getElem_cons more]
    simp [more, anyElements]
    rfl
  · have done : iter.slice.val.length ≤ iter.i := by omega
    simp [sliceAny, core.slice.iter.IteratorSliceIter.next,
      more, List.drop_eq_nil_of_le done, anyElements]

def assume (condition : Bool) : Result Unit :=
  if condition then ok () else fail .undef

instance optionDiscriminant {T : Type _} : Discriminant (Option T) Isize where
  read_discriminant residual :=
    match residual with
    | none => 0#isize
    | some _ => 1#isize

theorem option_never_discriminant_zero (residual : Option Never) :
    read_discriminant residual = 0#isize := by
  cases residual with
  | none => rfl
  | some impossible => nomatch impossible

instance resultDiscriminant {T E : Type _} : Discriminant (core.result.Result T E) Isize where
  read_discriminant value := match value with
    | .Ok _ => 0#isize
    | .Err _ => 1#isize

#print axioms slice_ascii_exact
#print axioms optimized_ascii_exact

end TrustedRustStdModel
