import ProductionText

open Aeneas Aeneas.Std Result WP m_bus_application_layer.data_information

namespace ProductionText

def characters (text : TextUnit) : List U8 :=
  if text.msb_first then text.bytes.val else text.bytes.val.reverse

theorem from_wire_correct (input : Slice U8) (msbFirst : Bool) :
    TextUnit.from_wire input msbFirst = ok ⟨input, msbFirst⟩ := rfl

theorem default_order (input : Slice U8) :
    TextUnit.new input = ok ⟨input, false⟩ := rfl

private theorem slice_eq (left right : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 left right
      ⦃ equal => equal ↔ left.val = right.val ⦄ := by
  apply spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 left right ?_)
  · intro equal matched
    simpa only [Slice.eq_iff] using matched
  · intro x y
    simp [spec_ok]

noncomputable def forwardAgainstReverse (left right : Slice U8) : Result Bool :=
  m_bus_application_layer.core.iter.traits.iterator.Iterator.eq.default
    (core.iter.traits.iterator.IteratorSliceIter U8)
    (core.iter.traits.collect.IntoIterator.Blanket
      (m_bus_application_layer.core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator
        (m_bus_application_layer.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U8)))
    (core.cmp.PartialEqShared core.cmp.PartialEqU8) ⟨left, 0⟩ ⟨⟨right, 0⟩⟩

noncomputable def reverseAgainstSlice (left right : Slice U8) : Result Bool :=
  m_bus_application_layer.core.iter.traits.iterator.Iterator.eq.default
    (m_bus_application_layer.core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator
      (m_bus_application_layer.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U8))
    (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8)
    (core.cmp.PartialEqShared core.cmp.PartialEqU8) ⟨⟨left, 0⟩⟩ right

theorem same_order (left right : TextUnit) (same : left.msb_first = right.msb_first) :
    TextUnit.Insts.CoreCmpPartialEqTextUnit.eq left right
      ⦃ equal => equal ↔ characters left = characters right ⦄ := by
  simp only [TextUnit.Insts.CoreCmpPartialEqTextUnit.eq, same, ↓reduceIte]
  apply spec_mono (slice_eq left.bytes right.bytes)
  intro equal matched
  cases order : right.msb_first <;> simpa [characters, same, order] using matched

theorem mixed_order_route (left right : TextUnit) (different : left.msb_first ≠ right.msb_first) :
    TextUnit.Insts.CoreCmpPartialEqTextUnit.eq left right =
      forwardAgainstReverse left.bytes right.bytes := by
  simp [TextUnit.Insts.CoreCmpPartialEqTextUnit.eq, different, forwardAgainstReverse,
    core.slice.Slice.iter, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default]

theorem text_eq (left right : TextUnit)
    (iteration : left.msb_first ≠ right.msb_first →
      forwardAgainstReverse left.bytes right.bytes
        ⦃ equal => equal ↔ left.bytes.val = right.bytes.val.reverse ⦄) :
    TextUnit.Insts.CoreCmpPartialEqTextUnit.eq left right
      ⦃ equal => equal ↔ characters left = characters right ⦄ := by
  by_cases same : left.msb_first = right.msb_first
  · exact same_order left right same
  · rw [mixed_order_route left right same]
    apply spec_mono (iteration same)
    intro equal matched
    rw [matched]
    cases leftOrder : left.msb_first <;> cases rightOrder : right.msb_first <;>
      simp_all [characters]
    constructor <;> intro h <;> simpa using congrArg List.reverse h

theorem str_eq (text : TextUnit) (other : Str)
    (asBytes : m_bus_application_layer.core.str.Str.as_bytes other = ok (show Slice U8 from other))
    (iteration : text.msb_first = false →
      reverseAgainstSlice text.bytes other
        ⦃ equal => equal ↔ text.bytes.val.reverse = (show Slice U8 from other).val ⦄) :
    TextUnit.Insts.CoreCmpPartialEqStr.eq text other
      ⦃ equal => equal ↔ characters text = (show Slice U8 from other).val ⦄ := by
  have bytes : m_bus_application_layer.core.str.Str.as_bytes other
      ⦃ bytes => bytes = (show Slice U8 from other) ⦄ := by
    rw [asBytes]
    exact (spec_ok _).2 rfl
  cases direction : text.msb_first
  · simp [TextUnit.Insts.CoreCmpPartialEqStr.eq, direction, characters, core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.rev.trait_default,
      core.iter.traits.iterator.Iterator.rev.default]
    apply spec_bind bytes
    intro obtained sameBytes
    rw [sameBytes]
    exact iteration direction
  · simp [TextUnit.Insts.CoreCmpPartialEqStr.eq, direction, characters]
    apply spec_bind bytes
    intro obtained sameBytes
    rw [sameBytes]
    exact slice_eq text.bytes other

#print axioms default_order
#print axioms same_order
#print axioms text_eq
#print axioms str_eq

end ProductionText
