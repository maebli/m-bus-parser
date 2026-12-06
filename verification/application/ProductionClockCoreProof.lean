import ProductionMessagePublic

open Aeneas Aeneas.Std Result WP m_bus_application_layer application_message m_bus_core data_information

namespace ProductionClock

abbrev Entry := ClockOperation × Usize × DataFieldCoding
abbrev Parsed (α : Type) := core.result.Result α ApplicationLayerError

def controlTable (protocol : ApplicationProtocol) (control : U8) : Option Entry :=
  match protocol, control with
  | .ClockSet, 0#uscalar => some (.Set, 6#usize, .DateTimeTypeI)
  | .ClockSet, 1#uscalar | .ClockAdjust, 1#uscalar => some (.Add, 3#usize, .DateTimeTypeJ)
  | .ClockSet, 2#uscalar | .ClockAdjust, 2#uscalar => some (.Subtract, 3#usize, .DateTimeTypeJ)
  | .ClockSet, 3#uscalar | .ClockAdjust, 3#uscalar => some (.Correct, 3#usize, .DateTimeTypeJ)
  | _, _ => none

def operation (protocol : ApplicationProtocol) (wire : List U8) : Parsed Entry :=
  match wire with
  | [] => .Err .InsufficientData
  | control :: _ => (controlTable protocol control).elim
      (.Err (.InvalidPayload (toStr "clock control"))) .Ok

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.option.Option.ok_or core.convert.FromSame.from

private theorem first (data : Slice U8) : core.slice.Slice.first data = ok data.val.head? := rfl

set_option linter.unusedSimpArgs false in
theorem operation_exact (protocol : ApplicationProtocol) (payload : Slice U8) :
    proof_clock_operation protocol payload = ok (operation protocol payload.val) := by
  rcases wire : payload.val with _ | ⟨control, tail⟩
  · simp [proof_clock_operation, operation, first, wire]
  · cases protocol <;> simp [proof_clock_operation, operation, first, wire, controlTable]
    all_goals
      repeat' (split <;> simp_all [ClockOperation.Insts.CoreCmpPartialEqClockOperation.eq, read_discriminant, UScalar.eq_equiv])
    all_goals simp [ClockOperation.read_discriminant]

private theorem scalar_sum (left right result : Usize) (value : result.val = left.val + right.val) :
    left + right = ok result := by
  have checked := Usize.add_spec (x := left) (y := right) (by
    rw [← value]
    scalar_tac)
  generalize evaluated : (left + right : Result Usize) = output
  rw [evaluated] at checked
  cases output using Result.cases <;> simp_all
  exact UScalar.eq_of_val_eq (by omega)

def shape (payload : Slice U8) (width : Nat) (optional : Bool) : Parsed Unit :=
  let required := 1 + width
  let count := payload.val.length
  if optional then
    if count = required ∨ count = 10 ∨ count = required + 4 ∨ count = 14 then .Ok ()
    else .Err (.InvalidPayload (toStr "clock optional fields"))
  else if count = required then .Ok ()
  else if count ≠ 14 then .Err (.InvalidDataLength 14#usize payload.len)
  else if (List.slice required 10 payload.val).any (· != 0#u8) ||
      payload.val.drop 10 != List.replicate 4 47#u8 then
    .Err (.InvalidPayload (toStr "clock verification"))
  else .Ok ()

@[local simp] private theorem byte_beq (a b : U8) : (a == b) = decide (a.val = b.val) := by
  by_cases equal : a = b
  · subst b
    simp
  · have unequal : a.val ≠ b.val := fun same => equal (UScalar.eq_of_val_eq same)
    simp [equal, unequal]

set_option linter.unusedSimpArgs false in
private theorem reserved_exact (bytes : Slice U8) (fit : bytes.val.length = 3 ∨ bytes.val.length = 6) :
    proof_bad_clock_reserved bytes = ok (bytes.val.any (· != 0#u8)) := by
  rcases wire : bytes.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, tail⟩⟩⟩⟩⟩⟩⟩
  all_goals simp [wire] at fit
  all_goals simp [proof_bad_clock_reserved, wire, Slice.index_usize]
  all_goals repeat' (split <;> simp_all [bne, UScalar.eq_equiv])

set_option linter.unusedSimpArgs false in
private theorem padding_exact (bytes : Slice U8) (fit : bytes.val.length = 14) :
    proof_bad_clock_padding bytes = ok (bytes.val.drop 10 != List.replicate 4 47#u8) := by
  rcases wire : bytes.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ |
      ⟨g, _ | ⟨h, _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | ⟨l, _ | ⟨m, _ | ⟨n, tail⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp [wire] at fit
  subst tail
  simp [proof_bad_clock_padding, wire, Slice.index_usize]
  repeat' (split <;> simp_all [bne, UScalar.eq_equiv])

set_option linter.unusedSimpArgs false in
theorem shape_exact (payload : Slice U8) (width : Usize) (optional : Bool)
    (validWidth : width = 3#usize ∨ width = 6#usize) :
    proof_check_clock_layout payload width optional = ok (shape payload width.val optional) := by
  let required := if width = 3#usize then 4#usize else 7#usize
  let extended := if width = 3#usize then 8#usize else 11#usize
  have requiredVal : required.val = 1 + width.val := by
    rcases validWidth with rfl | rfl <;> decide
  have extendedVal : extended.val = required.val + 4 := by
    rcases validWidth with rfl | rfl <;> decide
  have beforePad : required.val ≤ 10 := by rcases validWidth with rfl | rfl <;> decide
  have span : 10 - required.val = 3 ∨ 10 - required.val = 6 := by
    rcases validWidth with rfl | rfl <;> decide
  have added := scalar_sum 1#usize width required (by simpa using requiredVal)
  have optionalAdded := scalar_sum required 4#usize extended (by simpa using extendedVal)
  cases optional with
  | true =>
    simp [proof_check_clock_layout, shape, added, optionalAdded, UScalar.eq_equiv, ← requiredVal, ← extendedVal]
    split_ifs <;> simp_all
  | false =>
    by_cases basic : payload.val.length = required.val
    · simp [proof_check_clock_layout, shape, added, UScalar.eq_equiv, ← requiredVal, basic]
    · by_cases full : payload.val.length = 14
      · let reserved : Slice U8 := Slice.from (List.slice required.val 10 payload.val) (by
          have fit := payload.property
          scalar_tac)
        have reservedLen : reserved.val.length = 10 - required.val := by
          simp [reserved, List.slice, full]
          omega
        have reservedWidth : reserved.val.length = 3 ∨ reserved.val.length = 6 := by
          rw [reservedLen]
          exact span
        have sliceExact : core.slice.index.SliceIndexRangeUsizeSlice.get ⟨required, 10#usize⟩ payload =
            ok (some reserved) := by
          simp [core.slice.index.SliceIndexRangeUsizeSlice.get, UScalar.le_equiv, beforePad, full, reserved]
        simp [proof_check_clock_layout, shape, added, UScalar.eq_equiv, ← requiredVal, basic,
          require_length, full, core.slice.Slice.get, sliceExact, reserved_exact reserved reservedWidth,
          padding_exact payload full]
        split_ifs <;> simp_all [reserved]
        obtain ⟨x, member, bad⟩ := by assumption
        exact bad (by aesop)
      · simp [proof_check_clock_layout, shape, added, UScalar.eq_equiv, ← requiredVal, basic,
          require_length, full]

private theorem width_of_operation (protocol : ApplicationProtocol) (wire : List U8)
    (tag : ClockOperation) (width : Usize) (coding : DataFieldCoding)
    (selected : operation protocol wire = .Ok (tag, width, coding)) :
    width = 3#usize ∨ width = 6#usize := by
  rcases wire with _ | ⟨ci, tail⟩
  · cases selected
  · cases protocol <;> simp [operation, controlTable] at selected
    all_goals split at selected <;> simp_all

def fieldSlice (payload : Slice U8) (width : Usize) : Slice U8 :=
  Slice.from (List.slice 1 (1 + width.val) payload.val) (by
    have fit := payload.property
    scalar_tac)

noncomputable def valueExpected (coding : DataFieldCoding) (payload : Slice U8) (width : Usize) :
    Result (Parsed DataType) := do
  if 1 + width.val ≤ payload.val.length then
    let decoded ← proof_parse_clock_field coding (fieldSlice payload width)
    match decoded with
    | .Ok data => match data.value with
      | some value => ok (.Ok value)
      | none => ok (.Err (.InvalidPayload (toStr "clock time")))
    | .Err _ => ok (.Err (.InvalidPayload (toStr "clock time")))
  else ok (.Err .InsufficientData)

set_option linter.unusedSimpArgs false in
theorem value_exact (coding : DataFieldCoding) (payload : Slice U8) (width : Usize)
    (validWidth : width = 3#usize ∨ width = 6#usize) :
    proof_decode_clock_value coding payload width = valueExpected coding payload width := by
  let required := if width = 3#usize then 4#usize else 7#usize
  have requiredVal : required.val = 1 + width.val := by rcases validWidth with rfl | rfl <;> decide
  have validStart : 1 ≤ required.val := by omega
  have added := scalar_sum 1#usize width required (by simpa using requiredVal)
  unfold proof_decode_clock_value valueExpected
  simp [added, core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get,
    UScalar.le_equiv, validStart, requiredVal, fieldSlice]
  split
  · simp
    congr 1
    funext decoded
    cases decoded with
    | Err _ => rfl
    | Ok data => cases value : data.value <;> simp [value]
  · simp

noncomputable def expected (protocol : ApplicationProtocol) (payload : Slice U8) (optional : Bool) :
    Result (Parsed (ClockOperation × DataType)) := do
  match operation protocol payload.val with
  | .Err error => ok (.Err error)
  | .Ok (tag, width, coding) =>
    match shape payload width.val optional with
    | .Err error => ok (.Err error)
    | .Ok _ =>
      let value ← valueExpected coding payload width
      match value with
      | .Err error => ok (.Err error)
      | .Ok result => ok (.Ok (tag, result))

theorem parse_exact (protocol : ApplicationProtocol) (payload : Slice U8) (optional : Bool) :
    parse_clock protocol payload optional = expected protocol payload optional := by
  unfold parse_clock expected
  rw [operation_exact]
  cases selected : operation protocol payload.val with
  | Err error => simp
  | Ok selection =>
    obtain ⟨tag, width, coding⟩ := selection
    have validWidth := width_of_operation protocol payload.val tag width coding selected
    simp [shape_exact payload width optional validWidth]
    cases layout : shape payload width.val optional with
    | Err error => simp
    | Ok _ =>
      simp [value_exact coding payload width validWidth]
      congr 1
      funext result
      cases result <;> simp

def stripOptional (payload : Slice U8) : Slice U8 :=
  match payload.val with
  | a :: b :: _ => if a = 47#u8 ∧ b = 47#u8 then payload.drop 2#usize else payload
  | _ => payload

set_option linter.unusedSimpArgs false in
theorem strip_exact (payload : Slice U8) :
    proof_strip_clock_prefix payload = ok (stripOptional payload) := by
  rcases wire : payload.val with _ | ⟨a, _ | ⟨b, tail⟩⟩
  all_goals simp [proof_strip_clock_prefix, stripOptional, Slice.index_usize, wire,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  by_cases first : a = 47#u8 <;> by_cases second : b = 47#u8 <;> simp_all [UScalar.eq_equiv]

end ProductionClock
