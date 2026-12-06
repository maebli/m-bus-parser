import LongIdentificationProof
import LongManufacturerCodeProof
import LongDeviceTotal
import LongShortTransportHeader

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.m_bus_core

namespace OmsLongTransport

inductive LegacyControl where
  | response (lsbOrder : Bool)
  | send

def LegacyControl.controlInformation : LegacyControl → ControlInformation
  | .response order => .ResponseWithVariableDataStructure order
  | .send => .DataSentWithLongTransportLayer

def LegacyControl.order : LegacyControl → Bool
  | .response order => order
  | .send => false

def identificationBytes (control : LegacyControl) (id0 id1 id2 id3 : U8) :
    Aeneas.Std.Array U8 4#usize :=
  if control.order then Array.make 4#usize [id3, id2, id1, id0] else Array.make 4#usize [id0, id1, id2, id3]

private theorem iteratorNext (iter : core.slice.iter.Iter U8) :
    core.slice.iter.IteratorSliceIter.next iter =
      ok (iter.slice.val[iter.i]?, if iter.i < iter.slice.val.length then { iter with i := iter.i + 1 } else iter) := by
  by_cases inside : iter.i < iter.slice.val.length
  · simp [core.slice.iter.IteratorSliceIter.next, inside]
    exact Slice.getElem_Nat_eq iter.slice iter.i inside
  · have absent : iter.slice.val[iter.i]? = none := List.getElem?_eq_none (by omega)
    rw [absent]
    simp [core.slice.iter.IteratorSliceIter.next, inside]

set_option maxHeartbeats 1500000

macro "long_reads" : tactic =>
  `(tactic| simp [parse_long_user_data, LegacyControl.controlInformation, LegacyControl.order,
    long_identification_bytes, identificationBytes,
    core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    core.slice.Slice.iter, iteratorNext, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, *])

theorem identification_truncated (input : Slice U8) (ci : LegacyControl) (rawCi : U8)
    (short : input.val.length < 5) :
    parse_long_user_data ci.controlInformation rawCi input = ok (.Err .InsufficientData) := by
  rcases bytes : input.val with _ | ⟨tag, _ | ⟨id0, _ | ⟨id1, _ | ⟨id2, _ | ⟨id3, rest⟩⟩⟩⟩⟩
  all_goals rw [bytes] at short
  all_goals simp at short
  all_goals try omega
  all_goals rcases ci with ⟨_ | _⟩ | _ <;> long_reads

theorem identification_error (input : Slice U8) (ci : LegacyControl) (rawCi : U8)
    (tag id0 id1 id2 id3 : U8) (rest : List U8) (error : ApplicationLayerError)
    (bytes : input.val = tag :: id0 :: id1 :: id2 :: id3 :: rest)
    (decoded : IdentificationNumber.from_bcd_hex_digits (identificationBytes ci id0 id1 id2 id3) =
      ok (.Err error)) :
    parse_long_user_data ci.controlInformation rawCi input = ok (.Err error) := by
  rcases ci with ⟨_ | _⟩ | _ <;>
    simp [identificationBytes, LegacyControl.order] at decoded <;> long_reads

private theorem evaluated {α : Type} {computation : Result α} {post : α → Prop}
    (checked : computation ⦃ post ⦄) : ∃ result, computation = ok result ∧ post result := by
  cases h : computation <;> simp_all

theorem invalid_identification (input : Slice U8) (ci : LegacyControl) (rawCi : U8)
    (tag id0 id1 id2 id3 : U8) (rest : List U8) (partialValue : Nat)
    (bytes : input.val = tag :: id0 :: id1 :: id2 :: id3 :: rest)
    (invalid : MeterIdentification.decimalValue 0 (identificationBytes ci id0 id1 id2 id3).val.reverse =
      .error partialValue) :
    ∃ accumulator : U32, accumulator.val = partialValue ∧
      parse_long_user_data ci.controlInformation rawCi input =
        ok (.Err (.IdentificationNumberError (identificationBytes ci id0 id1 id2 id3) accumulator)) := by
  obtain ⟨outcome, computed, agrees⟩ :=
    evaluated (MeterIdentification.identification_correct (identificationBytes ci id0 id1 id2 id3))
  rw [invalid] at agrees
  cases outcome with
  | Ok value => simp [MeterIdentification.hasValue] at agrees
  | Err error =>
    cases error <;> simp [MeterIdentification.hasValue] at agrees
    rename_i reported accumulator
    obtain ⟨rfl, partialEq⟩ := agrees
    refine ⟨accumulator, partialEq.symm, ?_⟩
    apply identification_error input ci rawCi tag id0 id1 id2 id3 rest _ bytes
    simp [IdentificationNumber.from_bcd_hex_digits, computed,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem partial_header (input : Slice U8) (ci : LegacyControl) (rawCi : U8)
    (tag id0 id1 id2 id3 : U8) (rest : List U8)
    (bytes : input.val = tag :: id0 :: id1 :: id2 :: id3 :: rest)
    (short : rest.length < 8) :
    parse_long_user_data ci.controlInformation rawCi input = (do
      let identification ← IdentificationNumber.from_bcd_hex_digits (identificationBytes ci id0 id1 id2 id3)
      match identification with
      | .Err error => ok (.Err error)
      | .Ok _ => ok (.Err .InsufficientData)) := by
  have manufacturerTotal (word : U16) := evaluated (PackedManufacturer.from_id_correct word)
  have deviceTotal (byte : U8) := spec_exists (wireless_device_total byte)
  have statusReturns (byte : U8) : parse_status_field byte = ok byte := by
    obtain ⟨_, computed, rfl⟩ := evaluated (OmsShortTransport.status_preserved byte)
    simp [parse_status_field, computed]
  choose manufacturer manufacturerEq using manufacturerTotal
  choose device deviceEq using deviceTotal
  rcases rest with _ | ⟨m0, _ | ⟨m1, _ | ⟨ver, _ | ⟨dev, _ | ⟨access, _ | ⟨flags, _ | ⟨low, _ | ⟨high, tail⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at short
  all_goals try omega
  all_goals rcases ci with ⟨_ | _⟩ | _ <;> long_reads <;> congr 1
  all_goals funext outcome
  all_goals cases outcome <;> simp
  all_goals simp [lift]

theorem truncated_after_valid_identification (input : Slice U8) (ci : LegacyControl) (rawCi : U8)
    (tag id0 id1 id2 id3 : U8) (rest : List U8) (number : Nat)
    (bytes : input.val = tag :: id0 :: id1 :: id2 :: id3 :: rest)
    (short : rest.length < 8)
    (valid : MeterIdentification.decimalValue 0 (identificationBytes ci id0 id1 id2 id3).val.reverse =
      .ok number) :
    parse_long_user_data ci.controlInformation rawCi input = ok (.Err .InsufficientData) := by
  obtain ⟨outcome, computed, agrees⟩ :=
    evaluated (MeterIdentification.identification_correct (identificationBytes ci id0 id1 id2 id3))
  rw [valid] at agrees
  cases outcome with
  | Ok value =>
    rw [partial_header input ci rawCi tag id0 id1 id2 id3 rest bytes short]
    simp [IdentificationNumber.from_bcd_hex_digits, computed, core.result.Result.Insts.CoreOpsTry.branch]
  | Err error => cases error <;> simp [MeterIdentification.hasValue] at agrees

theorem complete_header (input : Slice U8) (ci : LegacyControl) (rawCi : U8)
    (tag id0 id1 id2 id3 manufacturerLow manufacturerHigh version device access status low high : U8)
    (payload : List U8)
    (bytes : input.val =
      tag :: id0 :: id1 :: id2 :: id3 :: manufacturerLow :: manufacturerHigh :: version ::
        device :: access :: status :: low :: high :: payload) :
    parse_long_user_data ci.controlInformation rawCi input = (do
      let identification ← IdentificationNumber.from_bcd_hex_digits (identificationBytes ci id0 id1 id2 id3)
      match identification with
      | .Err error => ok (.Err error)
      | .Ok id =>
        let manufacturer ← ManufacturerCode.from_id
          (core.num.U16.from_le_bytes (Array.make 2#usize [manufacturerLow, manufacturerHigh]))
        let deviceType ← DeviceType.Insts.CoreConvertFromU8.from device
        let statusField ← parse_status_field status
        let configuration ← ConfigurationField.from_bytes low high
        ok (.Ok (.VariableDataStructureWithLongTplHeader none none
          ⟨id, manufacturer, version, deviceType, ⟨rawCi, access, statusField, configuration⟩, ci.order⟩
          (input.drop 13#usize)))) := by
  have payloadSlice : core.slice.index.SliceIndexRangeUsizeSlice.get
      ⟨13#usize, input.len⟩ input = ok (some (input.drop 13#usize)) := by
    have start : 13 ≤ input.val.length := by simp [bytes]
    simp [core.slice.index.SliceIndexRangeUsizeSlice.get, UScalar.le_equiv, start,
      Slice.eq_iff, List.slice]
  rcases ci with ⟨_ | _⟩ | _ <;> long_reads <;> congr 1 <;> funext result <;> cases result <;>
    simp [lift]

#print axioms identification_truncated
#print axioms identification_error
#print axioms invalid_identification
#print axioms partial_header
#print axioms truncated_after_valid_identification
#print axioms complete_header

end OmsLongTransport
