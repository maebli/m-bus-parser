import WiredClockProof
import CalendarProofOnWiredExtent

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_core
open data_information application_message ProductionClock FieldDecode

namespace ProductionWiredClock

private abbrev reservedPredicate := proof_other_reserved_bytes.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool

private theorem reservedScan (rest : List U8) (iter : core.slice.iter.Iter U8) :
    TrustedRustStdModel.anyElements reservedPredicate rest iter ()
      ⦃ pair => pair.1 = rest.any (· != 0#u8) ⦄ := by
  induction rest generalizing iter with
  | nil => simp [TrustedRustStdModel.anyElements, spec_ok]
  | cons byte rest ih =>
    simp only [TrustedRustStdModel.anyElements, reservedPredicate, proof_other_reserved_bytes.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool.call_mut, bind_ok, List.any_cons]
    by_cases zero : byte = 0#u8
    · simpa [zero] using ih {iter with i := iter.i + 1}
    · simp [zero, spec_ok]

theorem reserved_bytes_exact (data : Slice U8) :
    proof_other_reserved_bytes data = ok (data.val.any (· != 0#u8)) := by
  have checked := reservedScan data.val ⟨data, 0⟩
  simp only [proof_other_reserved_bytes, core.slice.Slice.iter, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any,
    TrustedRustStdModel.sliceAny, List.drop_zero, bind_ok]
  cases run : TrustedRustStdModel.anyElements reservedPredicate data.val ⟨data, 0⟩ () using Result.cases <;>
    simp_all
  case ret pair => cases pair; simp_all

#print axioms reserved_bytes_exact

private theorem coding_of_operation (protocol : ApplicationProtocol) (wire : List U8)
    (tag : ClockOperation) (width : Usize) (coding : DataFieldCoding)
    (selected : operation protocol wire = .Ok (tag, width, coding)) :
    coding = .DateTimeTypeI ∨ coding = .DateTimeTypeJ := by
  rcases wire with _ | ⟨ci, tail⟩
  · cases selected
  · cases protocol <;> simp [operation, controlTable] at selected
    all_goals split at selected <;> simp_all

def clockField (coding : DataFieldCoding) (bytes : List U8) :
    core.result.Result Data variable_user_data.DataRecordError :=
  match coding with
  | .DateTimeTypeI => typeIOutcome bytes
  | _ => typeJOutcome bytes

def value (coding : DataFieldCoding) (payload : Slice U8) (width : Usize) : Parsed DataType :=
  if 1 + width.val ≤ payload.val.length then
    match clockField coding (List.slice 1 (1 + width.val) payload.val) with
    | .Ok data => data.value.elim (.Err (.InvalidPayload (toStr "clock time"))) .Ok
    | .Err _ => .Err (.InvalidPayload (toStr "clock time"))
  else .Err .InsufficientData

private theorem field (coding : DataFieldCoding) (bytes : Slice U8)
    (allowed : coding = .DateTimeTypeI ∨ coding = .DateTimeTypeJ) :
    proof_parse_clock_field coding bytes = ok (clockField coding bytes.val) := by
  rcases allowed with rfl | rfl
  · simpa [proof_parse_clock_field, DataFieldCoding.parse, core.option.Option.is_some_and, clockField] using ProductionCalendar.dateTimeI bytes false
  · simpa [proof_parse_clock_field, DataFieldCoding.parse, core.option.Option.is_some_and, clockField] using ProductionCalendar.timeJ bytes false

private theorem value_exact (coding : DataFieldCoding) (payload : Slice U8) (width : Usize)
    (allowed : coding = .DateTimeTypeI ∨ coding = .DateTimeTypeJ) :
    valueExpected coding payload width = ok (value coding payload width) := by
  unfold valueExpected value
  split
  · simp only [field _ _ allowed, bind_ok, fieldSlice, Slice.from_val]
    generalize clockField coding (List.slice 1 (1 + width.val) payload.val) = result
    cases result with
    | Err e => rfl
    | Ok data => cases present : data.value <;> simp [present]
  · rfl

def predicted (protocol : ApplicationProtocol) (payload : Slice U8) (optional : Bool) : Parsed (ClockOperation × DataType) :=
  match operation protocol payload.val with
  | .Err error => .Err error
  | .Ok (tag, width, coding) =>
    match shape payload width.val optional with
    | .Err error => .Err error
    | .Ok _ => match value coding payload width with
      | .Err error => .Err error
      | .Ok data => .Ok (tag, data)

theorem parse_value (protocol : ApplicationProtocol) (payload : Slice U8) (optional : Bool) :
    parse_clock protocol payload optional = ok (predicted protocol payload optional) := by
  rw [parse_exact]
  unfold expected predicted
  cases selected : operation protocol payload.val with
  | Err error => rfl
  | Ok choice =>
    obtain ⟨tag, width, coding⟩ := choice
    have allowed := coding_of_operation protocol payload.val tag width coding selected
    simp only
    cases checked : shape payload width.val optional with
    | Err error => rfl
    | Ok _ =>
      simp only [value_exact _ _ _ allowed, bind_ok]
      cases value coding payload width <;> rfl

def omsGen5 := false

def message (protocol : ApplicationProtocol) (wire : Slice U8) : Parsed ApplicationPayload :=
  let payload := stripOptional wire
  if !omsGen5 && payload.val.length != 14 then .Err (.InvalidDataLength 14#usize payload.len)
  else
    match predicted protocol payload omsGen5 with
    | .Err error => .Err error
    | .Ok (tag, result) => .Ok (.Clock tag result)

set_option linter.unusedSimpArgs false in
theorem payload_value (protocol : ApplicationProtocol) (wire : Slice U8)
    (clock : protocol = .ClockSet ∨ protocol = .ClockAdjust) :
    ApplicationMessage.proof_message_payload protocol wire = ok (message protocol wire) := by
  rcases clock with rfl | rfl
  all_goals simp [ApplicationMessage.proof_message_payload, message, omsGen5, strip_exact, require_length,
    UScalar.eq_equiv, parse_value, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  all_goals repeat' (split <;> simp_all)
  all_goals rfl

#print axioms payload_value
#print axioms parse_value

end ProductionWiredClock
