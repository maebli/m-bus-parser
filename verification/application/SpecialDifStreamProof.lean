import RecordIteratorProof
import SpecialDifRecordProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open RecordIterator (CompleteRun RecordResult)

namespace SpecialDifRecord

inductive Stream where
  | skipped (padding : List U8) (skippable : ∀ byte ∈ padding, DataField.skippedDif byte)
  | global (padding : List U8) (skippable : ∀ byte ∈ padding, DataField.skippedDif byte)
      (metadata : Metadata .globalReadout) (rest : Stream)
  | terminal (padding : List U8) (skippable : ∀ byte ∈ padding, DataField.skippedDif byte)
      (code : Code) (readsRest : code.readsRest = true) (metadata : Metadata code) (payload : List U8)

def Stream.bytes : Stream → List U8
  | .skipped padding _ => padding
  | .global padding _ _ rest => padding ++ Code.globalReadout.byte :: rest.bytes
  | .terminal padding _ code _ _ payload => padding ++ code.byte :: payload

def Stream.count : Stream → Nat
  | .skipped _ _ => 0
  | .global _ _ _ rest => rest.count + 1
  | .terminal _ _ _ _ _ _ => 1

def Stream.agrees : Stream → List RecordResult → Prop
  | .skipped _ _, [] => True
  | .global _ _ metadata rest, result :: results =>
    SpecialDifRecord.agrees .globalReadout metadata rest.bytes result ∧ rest.agrees results
  | .terminal _ _ code _ metadata payload, [result] =>
    SpecialDifRecord.agrees code metadata payload result
  | _, _ => False

private theorem padded_step (code : Code) (data : Slice U8) (header : Option LongTplHeader) (cursor : Usize)
    (padding tail : List U8) (skipped : ∀ byte ∈ padding, DataField.skippedDif byte)
    (wire : data.val.drop cursor.val = padding ++ code.byte :: tail) (metadata : Metadata code) :
    next_record data header cursor ⦃ fun (item, next) =>
      (∃ record, item = some record ∧ agrees code metadata tail record) ∧
      next.val = (if code.readsRest then data.val.length else cursor.val + padding.length + 1) ∧
      data.val.drop next.val = (if code.readsRest then [] else tail) ⦄ := by
  have length := congrArg List.length wire
  simp only [List.length_drop, List.length_append, List.length_cons] at length
  have bound : data.val.length ≤ Usize.max := by scalar_tac
  have startWithin : cursor.val + padding.length ≤ data.val.length := by omega
  let start := Usize.ofNatCore (cursor.val + padding.length) (by scalar_tac)
  have atStart : start.val = cursor.val + padding.length := rfl
  have suffix : data.val.drop start.val = code.byte :: tail := by
    rw [atStart, ← List.drop_drop, wire]
    simp
  rw [DataField.next_after_skipped_prefix data header cursor start padding (code.byte :: tail) wire atStart skipped]
  simpa only [atStart] using step code data header start tail suffix metadata

private theorem end_returned (data : Slice U8) (header : Option LongTplHeader) (cursor : Usize)
    (within : cursor.val ≤ data.val.length) (skipped : ∀ byte ∈ data.val.drop cursor.val, DataField.skippedDif byte) :
    next_record data header cursor = ok (none, data.len) := by
  have stopped := DataField.skipped_suffix_returns_none data header cursor within skipped
  cases returned : next_record data header cursor with
  | ret result =>
    rw [returned, spec_ok] at stopped
    exact congrArg ok stopped
  | vis effect continuation => simp [returned] at stopped
  | div => simp [returned] at stopped

theorem complete (data : Slice U8) (header : Option LongTplHeader) (cursor : Usize) (stream : Stream)
    (wire : data.val.drop cursor.val = stream.bytes) (within : cursor.val ≤ data.val.length) :
    ∃ records, CompleteRun data header cursor records data.len ∧ stream.agrees records ∧
      records.length = stream.count := by
  induction stream generalizing cursor with
  | skipped padding skippable =>
    exact ⟨[], .stop (end_returned data header cursor within (by simpa [wire, Stream.bytes] using skippable)),
      trivial, rfl⟩
  | global padding skippable metadata rest ih =>
    have checked := padded_step .globalReadout data header cursor padding rest.bytes skippable wire metadata
    cases returned : next_record data header cursor with
    | ret result =>
      obtain ⟨item, next⟩ := result
      rw [returned, spec_ok] at checked
      obtain ⟨⟨record, rfl, payload⟩, _, suffix⟩ := checked
      have nextWithin := (RecordIterator.returned_progress data header cursor next record returned).2
      obtain ⟨records, remaining, agreesRest, length⟩ := ih next suffix nextWithin
      exact ⟨record :: records, .yieldRecord returned remaining, ⟨payload, agreesRest⟩,
        by simp [Stream.count, length]⟩
    | vis effect continuation => simp [returned] at checked
    | div => simp [returned] at checked
  | terminal padding skippable code readsRest metadata payload =>
    have checked := padded_step code data header cursor padding payload skippable wire metadata
    cases returned : next_record data header cursor with
    | ret result =>
      obtain ⟨item, next⟩ := result
      rw [returned, spec_ok] at checked
      obtain ⟨⟨record, rfl, agreesRecord⟩, finished, _⟩ := checked
      have atEnd : next = data.len := UScalar.eq_of_val_eq (by simpa [readsRest, Slice.len] using finished)
      subst next
      have stopped := end_returned data header data.len (by simp) (by simp)
      exact ⟨[record], .yieldRecord returned (.stop stopped), agreesRecord, rfl⟩
    | vis effect continuation => simp [returned] at checked
    | div => simp [returned] at checked

def repeatGlobal (metadata : Metadata .globalReadout) : Nat → Stream
  | 0 => .skipped [] (by simp)
  | n + 1 => .global [] (by simp) metadata (repeatGlobal metadata n)

theorem global_count_sharp (data : Slice U8) (header : Option LongTplHeader) (n : Nat)
    (wire : data.val = List.replicate n 0x7F#u8) (metadata : Metadata .globalReadout) :
    ∃ records, CompleteRun data header 0#usize records data.len ∧
      (repeatGlobal metadata n).agrees records ∧ records.length = data.val.length ∧
      records.length = DataField.recordStartCount data.val := by
  have bytes : (repeatGlobal metadata n).bytes = List.replicate n 0x7F#u8 := by
    clear wire
    induction n with
    | zero => rfl
    | succ n ih => simp [repeatGlobal, Stream.bytes, Code.byte, ih, List.replicate_succ]
  have count : (repeatGlobal metadata n).count = n := by
    clear wire bytes
    induction n with
    | zero => rfl
    | succ n ih => simp [repeatGlobal, Stream.count, ih]
  obtain ⟨records, run, agreement, size⟩ := complete data header 0#usize (repeatGlobal metadata n)
    (by simpa [bytes] using wire) (by simp)
  have notSkipped : ¬ DataField.skippedDif 0x7F#u8 := by decide
  exact ⟨records, run, agreement, by simpa [count, wire] using size,
    by simpa [count, wire, DataField.recordStartCount, List.countP_replicate, notSkipped] using size⟩

#print axioms complete
#print axioms global_count_sharp

end SpecialDifRecord
