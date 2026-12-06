import LongIdentificationProof
import LongManufacturerCodeProof
import LongDeviceTotal
import LongShortTransportHeader

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.m_bus_core

namespace OmsMessageLongHeader

private def orderedId (order : Bool) (a b c d : U8) :=
  if order then Array.make 4#usize [d, c, b, a] else Array.make 4#usize [a, b, c, d]

def agrees (input : List U8) (lsbOrder : Bool) (ci : U8) :
    core.result.Result LongTplHeader ApplicationLayerError → Prop :=
  match input with
  | id0 :: id1 :: id2 :: id3 :: m0 :: m1 :: version :: device :: rest =>
    let digits := orderedId lsbOrder id0 id1 id2 id3
    match MeterIdentification.decimalValue 0 digits.val.reverse with
    | .error accumulator => fun result =>
      ∃ reported : U32, reported.val = accumulator ∧ result = .Err (.IdentificationNumberError digits reported)
    | .ok number => fun result =>
      match result with
      | .Err error => OmsShortTransport.agrees ci rest (.Err error)
      | .Ok header => header.identification_number.number.val = number ∧
        PackedManufacturer.hasCode (core.num.U16.from_le_bytes (Array.make 2#usize [m0, m1]))
          header.manufacturer ∧ header.version = version ∧
        DeviceType.Insts.CoreConvertFromU8.from device = ok header.device_type ∧
        OmsShortTransport.agrees ci rest (.Ok header.short_tpl_header) ∧ header.lsb_order = lsbOrder
  | _ => fun result => result = .Err .InsufficientData

theorem truncated (input : Slice U8) (order : Bool) (ci : U8) (short : input.val.length < 8) :
    LongTplHeader.parse input order ci = ok (.Err .InsufficientData) := by
  simp [LongTplHeader.parse, core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    Slice.length, Nat.not_le_of_lt short, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

private theorem prefix_correct (input : Slice U8) (order : Bool) (ci id0 id1 id2 id3 m0 m1 version device : U8)
    (rest : List U8) (wire : input.val = id0 :: id1 :: id2 :: id3 :: m0 :: m1 :: version :: device :: rest) :
    LongTplHeader.parse input order ci ⦃ agrees input.val order ci ⦄ := by
  let digits := orderedId order id0 id1 id2 id3
  have shuffled : long_identification_bytes id0 id1 id2 id3 order = ok digits := by
    cases order <;> rfl
  have value {α : Type} {computation : Result α} {post : α → Prop}
      (checked : computation ⦃ post ⦄) : ∃ result, computation = ok result ∧ post result := by
    cases h : computation <;> simp_all
  have tail : (input.drop 8#usize).val = rest := by simp [Slice.drop, wire]
  obtain ⟨id, idReturns, spec⟩ := value (MeterIdentification.identification_correct digits)
  obtain ⟨manufacturer, manufacturerReturns, code⟩ := value
    (PackedManufacturer.from_id_correct (core.num.U16.from_le_bytes (Array.make 2#usize [m0, m1])))
  obtain ⟨medium, mediumReturns, _⟩ := value (wireless_device_total device)
  obtain ⟨shortHeader, shortReturns, shortAgrees⟩ := value (OmsShortTransport.parse_correct (input.drop 8#usize) ci)
  rw [tail] at shortAgrees
  simp only [LongTplHeader.parse, core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    Slice.length, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
  simp [Slice.index_usize, wire, shuffled, IdentificationNumber.from_bcd_hex_digits, idReturns,
    core.result.Result.Insts.CoreOpsTry.branch, lift, manufacturerReturns, mediumReturns, shortReturns]
  dsimp only [digits] at *
  cases id with
  | Err error =>
    cases error <;> simp [MeterIdentification.hasValue] at spec
    obtain ⟨rfl, decoded⟩ := spec
    simp [agrees, decoded, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      spec_ok]
  | Ok id =>
    simp only [MeterIdentification.hasValue] at spec
    cases shortHeader <;> simp [agrees, spec,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      spec_ok, code, mediumReturns, shortAgrees]

theorem parse_correct (input : Slice U8) (order : Bool) (ci : U8) :
    LongTplHeader.parse input order ci ⦃ agrees input.val order ci ⦄ := by
  rcases wire : input.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, rest⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | simpa [wire] using prefix_correct input order ci _ _ _ _ _ _ _ _ _ wire
    | simp [truncated input order ci (by simp [wire]), agrees, spec_ok]

#print axioms parse_correct

end OmsMessageLongHeader
