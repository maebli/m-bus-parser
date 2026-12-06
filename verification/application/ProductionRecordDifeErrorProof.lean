import WiredRecordCursorProof
import HeaderStdOnFormatMessage

open m_bus_parser Aeneas Aeneas.Std Result WP
open m_bus_application_layer data_information data_record variable_user_data

namespace ProductionRecordDifeError

def extensionWidth (tail : List U8) : Nat := (tail.takeWhile ProductionDib.continued).length + 1

def extensionError (tail : List U8) : DataRecordError :=
  .DataInformationError (if 10 < extensionWidth tail then .DataTooLong else .DataTooShort)

private theorem malformed (input : Slice U8) (order : Bool) (head : U8) (tail : List U8)
    (bytes : input.val = head :: tail) (extended : ProductionDib.continued head = true)
    (bad : 10 < extensionWidth tail ∨ tail.length < extensionWidth tail) :
    DataRecord.parse input order 0#usize = ok (.Err (extensionError tail), input.len) := by
  have split : m_bus_parser.core.slice.Slice.split_first input ⦃ ProductionDib.splitAgrees input.val ⦄ := by
    rw [ProductionHeaderStd.split_exact]
    simp [bytes, ProductionDib.splitAgrees, Slice.drop]
  have checked := ProductionDib.header_correct input split ProductionHeaderStd.dife_count_exact
  have failed : ProductionDib.parse input = ok (.Err
      (if 10 < extensionWidth tail then .DataTooLong else .DataTooShort)) := by
    cases run : ProductionDib.parse input with
    | div => simp [run] at checked
    | vis _ _ => simp [run] at checked
    | ret parsed =>
      rw [run, spec_ok] at checked
      by_cases long : 10 < extensionWidth tail
      · have limit : 10 ≤ (tail.takeWhile ProductionDib.continued).length := by simpa [extensionWidth] using long
        simpa [ProductionDib.headerAgrees, bytes, extended, limit, long] using checked
      · have short := bad.resolve_left long
        have limit : ¬ 10 ≤ (tail.takeWhile ProductionDib.continued).length := by simpa [extensionWidth] using long
        have missing : tail.length ≤ (tail.takeWhile ProductionDib.continued).length := by simpa [extensionWidth] using short
        simpa [ProductionDib.headerAgrees, bytes, extended, limit, long, missing] using checked
  change DataInformationBlock.Insts.CoreConvertTryFromSharedASliceU8DataInformationError.try_from input = _ at failed
  have raw : RawDataRecordHeader.Insts.CoreConvertTryFromSharedASliceU8DataRecordError.try_from input =
      ok (.Err (extensionError tail)) := by
    simp [RawDataRecordHeader.Insts.CoreConvertTryFromSharedASliceU8DataRecordError.try_from,
      failed, extensionError, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      DataRecordError.Insts.CoreConvertFromDataInformationError.from]
  simp [DataRecord.parse, raw]

theorem first_error (input : Slice U8) (head : U8) (tail : List U8)
    (bytes : input.val = head :: tail) (ordinary : head.val % 16 ≠ 15)
    (extended : ProductionDib.continued head = true)
    (bad : 10 < extensionWidth tail ∨ tail.length < extensionWidth tail) :
    ProductionRecordIterator.next ⟨0#usize, input, false⟩ =
      ok (some (.Err (extensionError tail)), ⟨input.len, input, false⟩) := by
  have parsed := malformed input false head tail bytes extended bad
  have unchanged : input.drop 0#usize = input := by apply Slice.ext; simp [Slice.drop]
  have added : 0#usize + input.len = ok input.len := by
    have bound := Usize.add_spec (x := 0#usize) (y := input.len) (by simp)
    cases got : 0#usize + input.len with
    | div => simp [got] at bound
    | vis _ _ => simp [got] at bound
    | ret total =>
      rw [got, spec_ok] at bound
      have same : total = input.len := UScalar.eq_of_val_eq (by simpa using bound)
      rw [same]
  unfold ProductionRecordIterator.next
  rw [DataRecords.Insts.CoreIterTraitsIteratorIteratorResultDataRecordDataRecordError.next.eq_1]
  simp [UScalar.lt_equiv, bytes, core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch, DataInformationField.Insts.CoreConvertFromU8.from,
    ProductionRecordIterator.special_flag, ordinary, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    unchanged, parsed, added]

#print axioms first_error

end ProductionRecordDifeError
