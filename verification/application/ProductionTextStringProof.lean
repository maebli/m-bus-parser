import TextString

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information

namespace ProductionTextString

def characterBytes (text : TextUnit) : List U8 :=
  if text.msb_first then text.bytes.val else text.bytes.val.reverse

def utf8 (wire : List U8) : Option String :=
  String.fromUTF8? ⟨(wire.map (·.val.toUInt8)).toArray⟩

def latin1 (wire : List U8) : String :=
  String.ofList (wire.map fun byte => Char.ofNat byte.val)

def textOf (wire : List U8) : String :=
  (utf8 wire).getD (latin1 wire)

def Utf8Law : Prop :=
  ∀ bytes : alloc.vec.Vec U8, alloc.string.String.from_utf8 bytes ⦃ output =>
    match output with
    | .Ok value => utf8 bytes.slice.val = some value
    | .Err error => utf8 bytes.slice.val = none ∧ alloc.string.FromUtf8Error.into_bytes error = ok bytes ⦄

noncomputable def fallback (bytes : alloc.vec.Vec U8) : Result String := do
  let iter ← alloc.vec.IntoIteratorVec.into_iter bytes
  let mapped ← m_bus_application_layer.core.iter.traits.iterator.Iterator.map.default
    (core.iter.traits.iterator.IteratorVecIntoIter U8)
    P.Insts.CoreOpsFunctionFnMutTupleU8Char iter Char.Insts.CoreConvertFromU8.from
  core.iter.traits.iterator.Iterator.collect.default
    (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
      (core.iter.traits.iterator.IteratorVecIntoIter U8) P.Insts.CoreOpsFunctionFnMutTupleU8Char)
    alloc.string.String.Insts.CoreIterTraitsCollectFromIteratorChar mapped

def Latin1Law : Prop :=
  ∀ bytes : alloc.vec.Vec U8, fallback bytes = ok (latin1 bytes.slice.val)

theorem render_exact (utf8Law : Utf8Law) (latin1Law : Latin1Law) (text : TextUnit) :
    alloc.string.String.Insts.CoreConvertFromTextUnit.from text ⦃
      output => output = textOf (characterBytes text) ⦄ := by
  unfold alloc.string.String.Insts.CoreConvertFromTextUnit.from
  apply spec_bind (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 text.bytes (by
    intro byte _
    rfl))
  intro bytes copied
  apply spec_bind (Pₘ := fun prepared => prepared.slice.val = characterBytes text)
  · cases order : text.msb_first <;>
      simp [order, characterBytes, copied, core.slice.Slice.reverse, alloc.vec.Vec.deref_mut, lift, spec_ok]
  · intro prepared ordered
    apply spec_bind (utf8Law prepared)
    intro result checked
    cases result with
    | Ok value => exact (spec_ok _).mpr (by simp [textOf, ← ordered, checked])
    | Err error =>
      obtain ⟨failed, restored⟩ := checked
      simp only [restored, bind_ok]
      change fallback prepared ⦃ output => output = textOf (characterBytes text) ⦄
      rw [latin1Law prepared, spec_ok]
      simp [textOf, ← ordered, failed]

theorem utf8_and_latin1_example :
    textOf [0xC2#u8, 0xB3#u8] = "³" ∧ textOf [0xB3#u8] = "³" := by decide

#print axioms render_exact
#print axioms utf8_and_latin1_example

end ProductionTextString
