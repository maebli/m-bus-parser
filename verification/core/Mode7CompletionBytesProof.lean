import ProductionMode7

open Aeneas Aeneas.Std Result WP m_bus_core.decryption.mode7

namespace Mode7CompletionBytes

theorem padding_exact (data : Slice U8) (padding : U8) :
    proof_padding data padding = ok (data.val.all (· == padding)) := by
  rw [proof_padding.eq_def]
  rcases wire : data.val with _ | ⟨head, rest⟩ <;>
    simp [core.slice.Slice.is_empty, Slice.length, Slice.index_usize, wire,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  by_cases same : head = padding
  · have smaller : (data.drop 1#usize).val.length < data.val.length := by simp [wire]
    simpa [wire, same] using padding_exact (data.drop 1#usize) padding
  · simp [same]
termination_by data.val.length

def copyLeft (bytes : List U8) (source dest : Nat) : Nat → List U8
  | 0 => bytes
  | count + 1 =>
    copyLeft (bytes.set dest (bytes[source]?.getD 0#u8)) (source + 1) (dest + 1) count

@[simp] theorem copyLeft_length (bytes : List U8) (source dest count : Nat) :
    (copyLeft bytes source dest count).length = bytes.length := by
  induction count generalizing bytes source dest with
  | zero => rfl
  | succ count induction => simp [copyLeft, induction]

theorem copy_exact (target : Slice U8) (start stop dest : Usize)
    (ordered : start.val ≤ stop.val) (inRange : stop.val ≤ target.val.length)
    (leftward : dest.val ≤ start.val) :
    proof_copy_left target start stop dest ⦃ changed =>
      changed.val = copyLeft target.val start.val dest.val (stop.val - start.val) ⦄ := by
  rw [proof_copy_left.eq_def]
  have a : start ≤ stop := by simpa using ordered
  have b : stop ≤ target.len := by simpa using inRange
  have c : dest ≤ start := by simpa using leftward
  simp only [massert, a, b, c, ↓reduceIte, bind_ok]
  by_cases empty : stop.val = start.val
  · have done : ¬start < stop := by simpa using (show ¬start.val < stop.val by omega)
    simp [done, empty, copyLeft, spec_ok]
  · have notEmpty : start.val < stop.val := by omega
    have continuing : start < stop := by simpa using notEmpty
    have startFits : start.val < target.val.length := by omega
    have destFits : dest.val < target.val.length := by omega
    simp only [continuing, ↓reduceIte]
    step as ⟨byte, byteValue⟩
    step as ⟨updated, updateValue⟩
    step as ⟨next, nextValue⟩
    step as ⟨position, positionValue⟩
    have smaller : stop.val - next.val < stop.val - start.val := by omega
    have recur := copy_exact updated next stop position (by omega) (by simp_all) (by omega)
    apply spec_mono recur
    intro changed changedValue
    have more : stop.val - start.val = (stop.val - next.val) + 1 := by omega
    have read : target.val[start.val]?.getD 0#u8 = byte := by simp [List.getElem?_eq_getElem startFits, byteValue]
    simp [changedValue, more, copyLeft, read, updateValue, nextValue, positionValue]
termination_by stop.val - start.val

theorem copyLeft_splice (bytes : List U8) (source dest count : Nat)
    (inRange : source + count ≤ bytes.length) (leftward : dest ≤ source) :
    copyLeft bytes source dest count =
      bytes.take dest ++ (bytes.drop source).take count ++ bytes.drop (dest + count) := by
  induction count generalizing bytes source dest with
  | zero => simp [copyLeft]
  | succ count ih =>
    have sourceFits : source < bytes.length := by omega
    have destFits : dest < bytes.length := by omega
    let value := bytes[source]
    let updated := bytes.set dest value
    have get : bytes[source]?.getD 0#u8 = value := by simp [value, List.getElem?_eq_getElem sourceFits]
    have updateFits : source + 1 + count ≤ updated.length := by simp [updated]; omega
    have advanced : dest + 1 ≤ source + 1 := by omega
    rw [copyLeft, get, ih updated (source + 1) (dest + 1) updateFits advanced]
    have setFits : dest < updated.length := by simp [updated, destFits]
    have front : updated.take (dest + 1) = bytes.take dest ++ [value] := by
      rw [List.take_succ_eq_append_getElem setFits]
      simp [updated, List.take_set_of_le]
    have read : updated.drop (source + 1) = bytes.drop (source + 1) := by
      exact List.drop_set_of_lt (by omega)
    have tail : updated.drop (dest + 1 + count) = bytes.drop (dest + 1 + count) := by
      exact List.drop_set_of_lt (by omega)
    have middle : bytes.drop source = value :: bytes.drop (source + 1) :=
      List.drop_eq_getElem_cons sourceFits
    rw [front, read, tail, middle]
    simp [List.append_assoc, Nat.add_assoc, Nat.add_comm 1 count]

#print axioms copyLeft_splice
#print axioms padding_exact
#print axioms copy_exact

end Mode7CompletionBytes
