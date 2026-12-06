import RecordSize
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP
open m_bus_application_layer m_bus_application_layer.data_information

namespace DataField

private theorem highBit (byte : U8) :
    ((byte &&& 128#u8) = 0#u8) ↔ byte.val < 128 := by
  obtain ⟨⟨n⟩⟩ := byte
  change Fin 256 at n
  fin_cases n <;> decide

def extensionLength (count : Nat) (bytes : List U8) : Except DataInformationError Nat :=
  let continued := (bytes.takeWhile (fun b => decide (128 ≤ b.val))).length
  if 11 ≤ count + continued then .error .DataTooLong
  else if continued = bytes.length then .error .DataTooShort
  else .ok (count + continued + 1)

def countAgrees (expected : Except DataInformationError Nat) :
    core.result.Result Usize DataInformationError → Prop
  | .Ok size => expected = .ok size.val
  | .Err error => expected = .error error

private theorem loop_correct (remaining : List U8) (it : core.slice.iter.Iter U8) (count : Usize)
    (rest : it.slice.val.drop it.i = remaining) (bound : count.val < 11) :
    extension_count_loop it count ⦃ countAgrees (extensionLength count.val remaining) ⦄ := by
  induction remaining generalizing it count with
  | nil =>
    have exhausted : it.slice.val.length ≤ it.i := List.drop_eq_nil_iff.mp rest
    unfold extension_count_loop
    rw [loop.eq_1]
    simp [extension_count_loop.body, core.slice.iter.IteratorSliceIter.next,
      Nat.not_lt_of_ge exhausted, countAgrees, extensionLength, Nat.not_le_of_gt bound, spec_ok]
  | cons byte tail ih =>
    have within : it.i < it.slice.val.length := by
      by_contra! past
      simp [List.drop_eq_nil_of_le past] at rest
    rw [List.drop_eq_getElem_cons within] at rest
    obtain ⟨headEq, tailEq⟩ := List.cons.inj rest
    unfold extension_count_loop
    rw [loop.eq_1]
    simp [extension_count_loop.body, core.slice.iter.IteratorSliceIter.next, within, lift]
    step
    have currentByte : it.slice[it.i] = byte := headEq
    erw [currentByte]
    simp only [highBit]
    by_cases last : byte.val < 128
    · simp [last, Nat.not_le_of_gt last, countAgrees, extensionLength, x_post,
        Nat.not_le_of_gt bound, spec_ok]
    · have more : 128 ≤ byte.val := Nat.le_of_not_gt last
      by_cases limit : x = MAXIMUM_DATA_INFORMATION_SIZE
      · have countAtLimit : count.val + 1 = 11 := by
          simp [← x_post, limit, MAXIMUM_DATA_INFORMATION_SIZE]
        simp [last, limit, countAgrees, extensionLength, more, spec_ok]
        omega
      · have nextBound : x.val < 11 := by
          have : x.val ≠ 11 := fun h => limit (UScalar.eq_of_val_eq (by simpa [MAXIMUM_DATA_INFORMATION_SIZE] using h))
          omega
        have expected : extensionLength count.val (byte :: tail) = extensionLength x.val tail := by
          simp [extensionLength, more, x_post, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        simp [last, limit, expected]
        have result := ih ⟨it.slice, it.i + 1⟩ x tailEq nextBound
        simpa [extension_count_loop, extension_count_loop.body, core.slice.iter.IteratorSliceIter.next,
          lift, highBit] using result

private theorem count_correct (bytes : Slice U8) :
    extension_count bytes ⦃ countAgrees (extensionLength 0 bytes.val) ⦄ := by
  unfold extension_count
  simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using
    loop_correct bytes.val ⟨bytes, 0⟩ 0#usize (by simp) (by decide)

private theorem validCount {bytes : List U8} {size : Usize}
    (found : extensionLength 0 bytes = .ok size.val) : size.val ≤ bytes.length ∧ size.val ≤ 11 := by
  have bound := (List.takeWhile_sublist (l := bytes) (fun b : U8 => decide (128 ≤ b.val))).length_le
  simp only [extensionLength, Nat.zero_add] at found
  split at found <;> simp_all
  split at found <;> simp_all
  omega

def headerAgrees (bytes : List U8) : core.result.Result DataInformationBlock DataInformationError → Prop
  | result =>
    match bytes with
    | [] => result = .Err .NoData
    | first :: tail =>
      if first.val < 128 then
        result = .Ok ⟨⟨first⟩, none⟩
      else
        match extensionLength 0 tail, result with
        | .error expected, .Err actual => expected = actual
        | .ok count, .Ok ⟨field, some extensions⟩ =>
          field.data = first ∧ extensions.val = tail.take count
        | _, _ => False

theorem header_correct (data : Slice U8) :
    DataInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from data
      ⦃ headerAgrees data.val ⦄ := by
  unfold DataInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from
  rcases bytes : data.val with _ | ⟨first, tail⟩
  · simp [bytes, core.slice.Slice.is_empty, headerAgrees, spec_ok]
  simp [bytes, core.slice.Slice.is_empty, Slice.index_usize, DataInformationField.Insts.CoreConvertFromU8.from,
    DataInformationField.has_extension, lift, highBit]
  by_cases firstBit : first.val < 128
  · simp [Nat.not_le_of_gt firstBit, headerAgrees, firstBit, spec_ok]
  · simp [Nat.le_of_not_gt firstBit]
    step
    apply spec_bind (count_correct _)
    intro size counted
    have tailEq : s.val = tail := by simpa [bytes] using s_post
    rw [tailEq] at counted
    cases size with
    | Err error =>
      simp [countAgrees] at counted
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, spec_ok, headerAgrees, firstBit, counted]
    | Ok n =>
      simp [countAgrees] at counted
      obtain ⟨fits, limit⟩ := validCount counted
      simp [core.result.Result.Insts.CoreOpsTry.branch]
      step
      step
      simp [DataInformationFieldExtensions.new, spec_ok, headerAgrees, firstBit, counted,
        s1_post, List.slice, bytes, i1_post]

def specialMeaning (byte : U8) : SpecialFunctions :=
  match byte.val with
  | 0x0F => .ManufacturerSpecific
  | 0x1F => .MoreRecordsFollow
  | 0x2F => .IdleFiller
  | 0x7F => .GlobalReadoutRequest
  | _ => .Reserved

theorem specialFunction_correct (field : DataInformationField) :
    field.is_special_function = ok (decide (field.data.val % 16 = 15)) ∧
    field.special_function = ok (specialMeaning field.data) := by
  constructor
  · have mask : field.data.val &&& 15 = field.data.val % 16 :=
      Nat.and_two_pow_sub_one_eq_mod _ 4
    simp [DataInformationField.is_special_function, lift]
    constructor
    · intro same
      simpa [mask] using congrArg UScalar.val same
    · intro same
      apply UScalar.eq_of_val_eq
      simpa [mask] using same
  · obtain ⟨⟨⟨n⟩⟩⟩ := field
    change Fin 256 at n
    fin_cases n <;> rfl

def firstRecord (offset : Nat) : List U8 → Nat × Option SpecialFunctions
  | [] => (offset, none)
  | byte :: tail =>
    if byte.val % 16 = 15 then
      match specialMeaning byte with
      | .IdleFiller | .Reserved => firstRecord (offset + 1) tail
      | special => (offset, some special)
    else (offset, none)

private theorem nextRecordLoop_correct (data : Slice U8) (remaining : List U8) (offset : Usize)
    (rest : data.val.drop offset.val = remaining) :
    next_record_start_loop data offset
      ⦃ fun (next, special) => (next.val, special) = firstRecord offset.val remaining ⦄ := by
  induction remaining generalizing offset with
  | nil =>
    have exhausted : data.val.length ≤ offset.val := List.drop_eq_nil_iff.mp rest
    unfold next_record_start_loop
    rw [loop.eq_1]
    simp [next_record_start_loop.body, Slice.len, Nat.not_lt_of_ge exhausted, firstRecord, spec_ok]
  | cons byte tail ih =>
    have within : offset.val < data.val.length := by
      by_contra! past
      simp [List.drop_eq_nil_of_le past] at rest
    rw [List.drop_eq_getElem_cons within] at rest
    obtain ⟨headEq, tailEq⟩ := List.cons.inj rest
    unfold next_record_start_loop
    rw [loop.eq_1]
    simp [next_record_start_loop.body, Slice.len, within, Slice.index_usize,
      DataInformationField.Insts.CoreConvertFromU8.from]
    have currentByte : data[offset.val] = byte := headEq
    erw [currentByte]
    have meaning := specialFunction_correct ⟨byte⟩
    simp only [meaning.1, meaning.2, bind_ok]
    by_cases special : byte.val % 16 = 15
    · cases selected : specialMeaning byte <;> simp [special, selected, firstRecord, spec_ok]
      all_goals
        step
        have next := ih x (by simpa [x_post] using tailEq)
        simpa [next_record_start_loop, next_record_start_loop.body, Slice.len,
          Slice.index_usize, DataInformationField.Insts.CoreConvertFromU8.from, x_post] using next
    · simp [special, firstRecord, spec_ok]

theorem start_correct (data : Slice U8) (offset : Usize) :
    next_record_start data offset
      ⦃ fun (next, special) => (next.val, special) = firstRecord offset.val (data.val.drop offset.val) ⦄ := by
  simpa [next_record_start] using nextRecordLoop_correct data (data.val.drop offset.val) offset rfl

private theorem firstRecord_bounds (remaining : List U8) (offset : Nat) :
    offset ≤ (firstRecord offset remaining).1 ∧
      (firstRecord offset remaining).1 ≤ offset + remaining.length := by
  induction remaining generalizing offset with
  | nil => simp [firstRecord]
  | cons byte tail ih =>
    by_cases special : byte.val % 16 = 15
    · cases selected : specialMeaning byte <;> simp [firstRecord, special, selected]
      all_goals have bounds := ih (offset + 1); omega
    · simp [firstRecord, special]

theorem start_bounds (data : Slice U8) (offset : Usize) :
    next_record_start data offset
      ⦃ fun (next, _) => offset.val ≤ next.val ∧ next.val ≤ max offset.val data.val.length ⦄ := by
  apply spec_mono (start_correct data offset)
  rintro ⟨next, special⟩ agreement
  have bounds := firstRecord_bounds (data.val.drop offset.val) offset.val
  rw [← agreement] at bounds
  simp only [List.length_drop] at bounds
  have maximum : offset.val + (data.val.length - offset.val) = max offset.val data.val.length := by omega
  rw [maximum] at bounds
  exact bounds


def skippedDif (byte : U8) : Prop :=
  byte.val % 16 = 15 ∧ byte.val ≠ 0x0F ∧ byte.val ≠ 0x1F ∧ byte.val ≠ 0x7F

instance (byte : U8) : Decidable (skippedDif byte) := by
  unfold skippedDif
  infer_instance

def recordStartCount (bytes : List U8) : Nat :=
  bytes.countP (fun byte => !decide (skippedDif byte))

private theorem skipped_iff (byte : U8) : skippedDif byte ↔
    byte.val % 16 = 15 ∧ (specialMeaning byte = .IdleFiller ∨ specialMeaning byte = .Reserved) := by
  unfold skippedDif specialMeaning
  split <;> simp_all


theorem firstRecord_skipped_prefix (padding rest : List U8) (offset : Nat)
    (skipped : ∀ byte ∈ padding, skippedDif byte) :
    firstRecord offset (padding ++ rest) = firstRecord (offset + padding.length) rest := by
  induction padding generalizing offset with
  | nil => simp
  | cons byte bytes ih =>
    have ⟨special, kind⟩ := (skipped_iff byte).mp (skipped byte (by simp))
    have tail := ih (offset + 1) (fun b member => skipped b (by simp [member]))
    have shift : offset + (byte :: bytes).length = offset + 1 + bytes.length := by simp; omega
    rw [shift]
    rcases kind with idle | reserved
    · simpa only [List.cons_append, firstRecord, ite_eq_left special, idle] using tail
    · simpa only [List.cons_append, firstRecord, ite_eq_left special, reserved] using tail

private theorem firstRecord_candidate (bytes : List U8) (offset : Nat)
    (beforeEnd : (firstRecord offset bytes).1 < offset + bytes.length) :
    ∃ byte, bytes[(firstRecord offset bytes).1 - offset]? = some byte ∧ ¬skippedDif byte := by
  induction bytes generalizing offset with
  | nil => simp [firstRecord] at beforeEnd
  | cons byte tail ih =>
    by_cases skipped : skippedDif byte
    · have advance : firstRecord offset (byte :: tail) = firstRecord (offset + 1) tail := by
        simpa using firstRecord_skipped_prefix [byte] tail offset (by simpa using skipped)
      rw [advance] at beforeEnd ⊢
      have inside : (firstRecord (offset + 1) tail).1 < (offset + 1) + tail.length := by
        simp at beforeEnd
        omega
      obtain ⟨found, read, candidate⟩ := ih (offset + 1) inside
      have lower := (firstRecord_bounds tail (offset + 1)).1
      have index : (firstRecord (offset + 1) tail).1 - offset =
          ((firstRecord (offset + 1) tail).1 - (offset + 1)) + 1 := by omega
      exact ⟨found, by simpa [index] using read, candidate⟩
    · have atHead : (firstRecord offset (byte :: tail)).1 = offset := by
        by_cases special : byte.val % 16 = 15
        · cases kind : specialMeaning byte <;> simp_all [firstRecord, skipped_iff]
        · simp [firstRecord, special]
      exact ⟨byte, by simp [atHead], skipped⟩

theorem start_candidate (data : Slice U8) (cursor : Usize) (within : cursor.val ≤ data.val.length) :
    next_record_start data cursor ⦃ fun (start, _) =>
      ∀ beforeEnd : start.val < data.val.length, ¬skippedDif data.val[start.val] ⦄ := by
  apply spec_mono (start_correct data cursor)
  rintro ⟨start, kind⟩ selected beforeEnd
  have position := congrArg Prod.fst selected
  change start.val = (firstRecord cursor.val (data.val.drop cursor.val)).1 at position
  have inside : (firstRecord cursor.val (data.val.drop cursor.val)).1 <
      cursor.val + (data.val.drop cursor.val).length := by simp only [← position, List.length_drop]; omega
  obtain ⟨byte, read, candidate⟩ := firstRecord_candidate _ _ inside
  have lower := (firstRecord_bounds (data.val.drop cursor.val) cursor.val).1
  rw [← position] at lower read
  rw [List.getElem?_drop, Nat.add_sub_of_le lower, List.getElem?_eq_getElem beforeEnd] at read
  exact Option.some.inj read ▸ candidate

#print axioms start_candidate

theorem next_after_skipped_prefix (data : Slice U8) (header : Option LongTplHeader)
    (cursor start : Usize) (padding rest : List U8)
    (wire : data.val.drop cursor.val = padding ++ rest)
    (atStart : start.val = cursor.val + padding.length)
    (skipped : ∀ byte ∈ padding, skippedDif byte) :
    next_record data header cursor = next_record data header start := by
  have suffix : data.val.drop start.val = rest := by
    rw [atStart, ← List.drop_drop, wire]
    simp
  have agree : firstRecord cursor.val (data.val.drop cursor.val) =
      firstRecord start.val (data.val.drop start.val) := by
    rw [wire, suffix, atStart]
    exact firstRecord_skipped_prefix padding rest cursor.val skipped
  have scan := start_correct data cursor
  have later := start_correct data start
  suffices same : next_record_start data cursor = next_record_start data start by
    unfold next_record
    rw [same]
  cases a : next_record_start data cursor with
  | div => simp [a] at scan
  | vis _ _ => simp [a] at scan
  | ret pair =>
    cases b : next_record_start data start with
    | div => simp [b] at later
    | vis _ _ => simp [b] at later
    | ret other =>
      rcases pair with ⟨p, kind⟩
      rcases other with ⟨q, otherKind⟩
      rw [a, spec_ok] at scan
      rw [b, spec_ok] at later
      have both := Prod.mk.inj (scan.trans (agree.trans later.symm))
      rw [UScalar.eq_of_val_eq both.1, both.2]

#print axioms next_after_skipped_prefix

private theorem scan_exhausts (bytes : List U8) (offset : Nat) :
    (firstRecord offset bytes).1 = offset + bytes.length ↔ ∀ byte ∈ bytes, skippedDif byte := by
  induction bytes generalizing offset with
  | nil => simp [firstRecord]
  | cons byte tail ih =>
    by_cases special : byte.val % 16 = 15
    · have shift : offset + (byte :: tail).length = (offset + 1) + tail.length := by simp; omega
      rw [shift, List.forall_mem_cons]
      cases kind : specialMeaning byte <;>
        simp [firstRecord, special, kind, ih, skipped_iff] <;> omega
    · simp [firstRecord, special, skipped_iff]

theorem skips_to_end (data : Slice U8) (cursor : Usize) (within : cursor.val ≤ data.val.length) :
    next_record_start data cursor ⦃ fun (offset, _) =>
      offset.val = data.val.length ↔ ∀ byte ∈ data.val.drop cursor.val, skippedDif byte ⦄ := by
  apply spec_mono (start_correct data cursor)
  rintro ⟨offset, special⟩ scanned
  have selected := congrArg Prod.fst scanned
  have available : cursor.val + (data.val.drop cursor.val).length = data.val.length := by simp; omega
  simpa only [← selected, available] using scan_exhausts (data.val.drop cursor.val) cursor.val

theorem skipped_suffix_returns_none (data : Slice U8) (header : Option LongTplHeader) (cursor : Usize)
    (within : cursor.val ≤ data.val.length) (skipped : ∀ byte ∈ data.val.drop cursor.val, skippedDif byte) :
    next_record data header cursor ⦃ result => result = (none, data.len) ⦄ := by
  unfold next_record
  apply spec_bind (skips_to_end data cursor within)
  rintro ⟨offset, special⟩ exactEnd
  have atEnd : offset = data.len := UScalar.eq_of_val_eq (exactEnd.mpr skipped)
  subst offset
  simp [spec_ok]

#print axioms skips_to_end
#print axioms skipped_suffix_returns_none

theorem next_terminal (data : Slice U8) (header : Option LongTplHeader) (cursor : Usize)
    (past : data.val.length ≤ cursor.val) :
    next_record data header cursor ⦃ result => result = (none, cursor) ⦄ := by
  unfold next_record
  apply spec_bind (start_bounds data cursor)
  rintro ⟨offset, special⟩ ⟨lower, upper⟩
  have same : offset = cursor := by
    apply UScalar.eq_of_val_eq
    rw [max_eq_left past] at upper
    omega
  subst offset
  simp [Slice.len, past, spec_ok]

set_option maxHeartbeats 1500000 in
theorem next_progress (data : Slice U8) (header : Option LongTplHeader) (cursor : Usize)
    (within : cursor.val ≤ data.val.length)
    (decode : ∀ start : Usize, cursor.val ≤ start.val → ∀ inside : start.val < data.val.length,
      ¬skippedDif data.val[start.val] →
      let remaining := data.drop start
      data_record.DataRecord.parse remaining header 0#usize
        ⦃ fun (_, consumed) => 0 < consumed.val ∧ consumed.val ≤ remaining.val.length ⦄) :
    next_record data header cursor ⦃ fun (record, next) =>
      match record with
      | none => next.val = data.val.length
      | some _ => cursor.val < next.val ∧ next.val ≤ data.val.length ⦄ := by
  unfold next_record
  apply spec_bind (spec_and (start_bounds data cursor) (start_candidate data cursor within))
  rintro ⟨offset, special⟩ ⟨⟨lower, upper⟩, candidate⟩
  rw [max_eq_right within] at upper
  by_cases atEnd : offset.val = data.val.length
  · simp [Slice.len, atEnd, spec_ok]
  · have beforeEnd : offset.val < data.val.length := by omega
    have suffixLength : (data.drop offset).val.length = data.val.length - offset.val := by simp
    simp [Slice.len, Nat.not_le_of_gt beforeEnd, core.slice.index.SliceIndexRangeFromUsizeSlice.index, upper]
    have consumed_ok := decode offset lower beforeEnd (candidate beforeEnd)
    rcases special with _ | (special | special | special | special | special)
    · apply spec_bind consumed_ok
      rintro ⟨record, consumed⟩ ⟨positive, fits⟩
      step
      omega
    · apply spec_bind consumed_ok
      rintro ⟨record, consumed⟩ _
      simp [spec_ok]
      omega
    · apply spec_bind consumed_ok
      rintro ⟨record, consumed⟩ _
      simp [spec_ok]
      omega
    · apply spec_bind consumed_ok
      rintro ⟨record, consumed⟩ ⟨positive, fits⟩
      step
      omega
    · apply spec_bind consumed_ok
      rintro ⟨record, consumed⟩ ⟨positive, fits⟩
      step
      omega
    · step
      apply spec_bind consumed_ok
      rintro ⟨record, consumed⟩ _
      simp [spec_ok]
      omega

theorem bind_returns {α β : Type} {m : Result α} {k : α → Result β} {value : β}
    (returned : Std.bind m k = ok value) : ∃ x, m = ok x ∧ k x = ok value := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using returned⟩
  | vis e k => simp at returned
  | div => simp at returned

private theorem terminal_scan (data : Slice U8) (header : Option LongTplHeader) (cursor next : Usize)
    (finished : next_record data header cursor = ok (none, next)) :
    next.val = max cursor.val data.val.length ∧ (∀ byte ∈ data.val.drop cursor.val, skippedDif byte) := by
  unfold next_record at finished
  obtain ⟨⟨offset, special⟩, scanned, atOffset⟩ := bind_returns finished
  by_cases past : data.val.length ≤ offset.val
  · have same : offset = next := by simpa [Slice.len, past] using atOffset
    have bounds := start_bounds data cursor
    rw [scanned] at bounds
    have ⟨lower, upper⟩ := (spec_ok _).mp bounds
    rw [← same]
    refine ⟨Nat.le_antisymm upper (max_le lower past), ?_⟩
    by_cases within : cursor.val ≤ data.val.length
    · have classified := skips_to_end data cursor within
      rw [scanned] at classified
      exact ((spec_ok _).mp classified).mp (by rw [max_eq_right within] at upper; omega)
    · simp [List.drop_eq_nil_iff.mpr (Nat.le_of_not_ge within)]
  · simp [Slice.len, past] at atOffset
    obtain ⟨remaining, _, parsed⟩ := bind_returns atOffset
    rcases special with _ | (special | special | special | special | special)
    case some.GlobalReadoutRequest =>
      obtain ⟨_, _, returned⟩ := bind_returns parsed
      obtain ⟨⟨_, _⟩, _, impossible⟩ := bind_returns returned
      simp at impossible
    all_goals obtain ⟨⟨_, _⟩, _, tail⟩ := bind_returns parsed
    all_goals simp at tail
    all_goals
      obtain ⟨_, _, impossible⟩ := bind_returns tail
      simp at impossible

theorem terminal_cursor (data : Slice U8) (header : Option LongTplHeader) (cursor next : Usize)
    (finished : next_record data header cursor = ok (none, next)) :
    next.val = max cursor.val data.val.length :=
  (terminal_scan data header cursor next finished).1

theorem returns_none_iff (data : Slice U8) (header : Option LongTplHeader) (cursor next : Usize) :
    next_record data header cursor = ok (none, next) ↔
      next.val = max cursor.val data.val.length ∧ (∀ byte ∈ data.val.drop cursor.val, skippedDif byte) := by
  constructor
  · exact terminal_scan data header cursor next
  · rintro ⟨endOffset, skipped⟩
    suffices checked : next_record data header cursor ⦃ result => result = (none, next) ⦄ by
      cases returned : next_record data header cursor with
      | ret value =>
        rw [returned, spec_ok] at checked
        rw [checked]
      | vis effect continuation => simp [returned] at checked
      | div => simp [returned] at checked
    by_cases within : cursor.val ≤ data.val.length
    · rw [max_eq_right within] at endOffset
      rw [show next = data.len from UScalar.eq_of_val_eq endOffset]
      exact skipped_suffix_returns_none data header cursor within skipped
    · have past := Nat.le_of_not_ge within
      rw [max_eq_left past] at endOffset
      rw [show next = cursor from UScalar.eq_of_val_eq endOffset]
      exact next_terminal data header cursor past

#print axioms returns_none_iff

theorem next_none_is_permanent (data : Slice U8) (header : Option LongTplHeader)
    (cursor next : Usize) (finished : next_record data header cursor = ok (none, next)) :
    next_record data header next ⦃ result => result = (none, next) ⦄ := by
  apply next_terminal
  rw [terminal_cursor data header cursor next finished]
  exact Nat.le_max_right _ _

#print axioms terminal_cursor
#print axioms next_terminal
#print axioms next_progress
#print axioms next_none_is_permanent

#print axioms start_correct
#print axioms start_bounds

#print axioms header_correct
#print axioms specialFunction_correct

end DataField
