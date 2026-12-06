import DifeScanProof
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.data_information

noncomputable section
namespace ProductionDifMetadata

abbrev convert := DataInformation.Insts.CoreConvertTryFromShared0DataInformationBlockDataInformationError.try_from

def functionOf (byte : U8) : FunctionField :=
  match byte.val / 16 % 4 with
  | 0 => .InstantaneousValue
  | 1 => .MaximumValue
  | 2 => .MinimumValue
  | _ => .ValueDuringErrorState

def specialOf (byte : U8) : SpecialFunctions :=
  match byte.val with
  | 15 => .ManufacturerSpecific
  | 31 => .MoreRecordsFollow
  | 47 => .IdleFiller
  | 127 => .GlobalReadoutRequest
  | _ => .Reserved

def codingOf (byte : U8) : DataFieldCoding :=
  match byte.val % 16 with
  | 0 => .NoData
  | 1 => .Integer8Bit
  | 2 => .Integer16Bit
  | 3 => .Integer24Bit
  | 4 => .Integer32Bit
  | 5 => .Real32Bit
  | 6 => .Integer48Bit
  | 7 => .Integer64Bit
  | 8 => .SelectionForReadout
  | 9 => .BCD2Digit
  | 10 => .BCD4Digit
  | 11 => .BCD6Digit
  | 12 => .BCD8Digit
  | 13 => .VariableLength
  | 14 => .BCDDigit12
  | _ => .SpecialFunctions (specialOf byte)

def metadata (byte : U8) (storage tariff device : U64) (more : Bool) (size : Usize) :
    DataInformation :=
  ⟨storage, tariff, device, functionOf byte, codingOf byte, if more then some () else none, size⟩

def baseStorage (byte : U8) : U64 := ⟨BitVec.ofNat 64 (byte.val / 64 % 2)⟩

def baseExtension (byte : U8) : Bool := decide (128 ≤ byte.val)

private theorem shifted_function (byte : U8) :
    (byte &&& 48#u8) >>> 4#i32 = ok (⟨(byte.bv.extractLsb' 4 2).zeroExtend 8⟩ : U8) := by
  change ok (⟨(byte.bv &&& 48#8) >>> 4⟩ : U8) = _
  congr 2
  obtain ⟨⟨raw⟩⟩ := byte
  change Fin 256 at raw
  fin_cases raw <;> rfl

private theorem shifted_storage (byte : U8) :
    (byte &&& 64#u8) >>> 6#i32 = ok (⟨(byte.bv.extractLsb' 6 1).zeroExtend 8⟩ : U8) := by
  change ok (⟨(byte.bv &&& 64#8) >>> 6⟩ : U8) = _
  congr 2
  obtain ⟨⟨raw⟩⟩ := byte
  change Fin 256 at raw
  fin_cases raw <;> rfl

private def fnLookup (bits : U8) : Result FunctionField :=
  match bits with
    | 0#uscalar => ok data_information.FunctionField.InstantaneousValue
    | 1#uscalar => ok data_information.FunctionField.MaximumValue
    | 2#uscalar => ok data_information.FunctionField.MinimumValue
    | _ => ok data_information.FunctionField.ValueDuringErrorState

private def codeLookup (bits : U8) (field : DataInformationField) : Result DataFieldCoding :=
  match bits with
    | 0#uscalar => ok data_information.DataFieldCoding.NoData
    | 1#uscalar => ok data_information.DataFieldCoding.Integer8Bit
    | 2#uscalar => ok data_information.DataFieldCoding.Integer16Bit
    | 3#uscalar => ok data_information.DataFieldCoding.Integer24Bit
    | 4#uscalar => ok data_information.DataFieldCoding.Integer32Bit
    | 5#uscalar => ok data_information.DataFieldCoding.Real32Bit
    | 6#uscalar => ok data_information.DataFieldCoding.Integer48Bit
    | 7#uscalar => ok data_information.DataFieldCoding.Integer64Bit
    | 8#uscalar => ok data_information.DataFieldCoding.SelectionForReadout
    | 9#uscalar => ok data_information.DataFieldCoding.BCD2Digit
    | 10#uscalar => ok data_information.DataFieldCoding.BCD4Digit
    | 11#uscalar => ok data_information.DataFieldCoding.BCD6Digit
    | 12#uscalar => ok data_information.DataFieldCoding.BCD8Digit
    | 13#uscalar => ok data_information.DataFieldCoding.VariableLength
    | 14#uscalar => ok data_information.DataFieldCoding.BCDDigit12
    | 15#uscalar =>
      do
      let sf ← data_information.DataInformationField.special_function field
      ok (data_information.DataFieldCoding.SpecialFunctions sf)
    | _ => fail Error.panic

private theorem special_exact (byte : U8) :
    DataInformationField.special_function ⟨byte⟩ = ok (specialOf byte) := by
  unfold DataInformationField.special_function specialOf
  split
  · rename_i eq; change byte = 15#u8 at eq; rw [eq]; rfl
  · rename_i eq; change byte = 31#u8 at eq; rw [eq]; rfl
  · rename_i eq; change byte = 47#u8 at eq; rw [eq]; rfl
  · rename_i eq; change byte = 127#u8 at eq; rw [eq]; rfl
  · rename_i n15 n31 n47 n127
    have not15 : byte.val ≠ 15 := fun h => n15 (UScalar.eq_of_val_eq (by change byte.val = 15; exact h))
    have not31 : byte.val ≠ 31 := fun h => n31 (UScalar.eq_of_val_eq (by change byte.val = 31; exact h))
    have not47 : byte.val ≠ 47 := fun h => n47 (UScalar.eq_of_val_eq (by change byte.val = 47; exact h))
    have not127 : byte.val ≠ 127 := fun h => n127 (UScalar.eq_of_val_eq (by change byte.val = 127; exact h))
    split <;> simp_all

private theorem fn_exact (byte bits : U8) (key : bits.val = byte.val / 16 % 4) :
    fnLookup bits = ok (functionOf byte) := by
  have bound : bits.val < 4 := by omega
  unfold functionOf
  rw [← key]
  let index : Fin 4 := ⟨bits.val, bound⟩
  have concrete : bits = ⟨BitVec.ofNat 8 index.val⟩ := by
    apply UScalar.eq_of_val_eq
    have width : bits.val < 256 := by scalar_tac
    change bits.val = bits.val % 256
    omega
  rw [concrete]
  revert concrete
  generalize index = small
  intro concrete
  fin_cases small
  all_goals
    rfl

private theorem code_exact (byte bits : U8) (key : bits.val = byte.val % 16) :
    codeLookup bits ⟨byte⟩ = ok (codingOf byte) := by
  have bound : bits.val < 16 := by omega
  unfold codingOf
  rw [← key]
  let index : Fin 16 := ⟨bits.val, bound⟩
  have concrete : bits = ⟨BitVec.ofNat 8 index.val⟩ := by
    apply UScalar.eq_of_val_eq
    have width : bits.val < 256 := by scalar_tac
    change bits.val = bits.val % 256
    omega
  rw [concrete]
  revert concrete
  generalize index = small
  intro concrete
  fin_cases small
  all_goals
    first | rfl | (simp [codeLookup, special_exact]; rfl)

theorem finish_exact (byte : U8) (storage tariff device : U64) (more : Bool) (size : Usize) :
    proof_dif_finish ⟨byte⟩ storage tariff device more size =
      ok (.Ok (metadata byte storage tariff device more size)) := by
  let fnBits : U8 := ⟨(byte.bv.extractLsb' 4 2).zeroExtend 8⟩
  have fnVal : fnBits.val = byte.val / 16 % 4 := by
    change (⟨(byte.bv.extractLsb' 4 2).zeroExtend 8⟩ : U8).val = _
    rw [← UScalar.bv_toNat]
    simp [Nat.shiftRight_eq_div_pow]
    omega
  have nibbleVal : (byte &&& 15#u8).val = byte.val % 16 := by
    change byte.val &&& (2^4 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  simp only [proof_dif_finish, lift, bind_ok, shifted_function]
  change (do
    let function ← fnLookup fnBits
    let coding ← codeLookup (byte &&& 15#u8) ⟨byte⟩
    if more then ok (core.result.Result.Ok (DataInformation.mk storage tariff device function coding (some ()) size))
    else ok (core.result.Result.Ok (DataInformation.mk storage tariff device function coding none size))) = _
  rw [fn_exact byte fnBits fnVal, code_exact byte (byte &&& 15#u8) nibbleVal]
  cases more <;> simp [metadata]

private theorem storage_exact (byte : U8) :
    core.convert.num.FromU64U8.from ⟨(byte.bv.extractLsb' 6 1).zeroExtend 8⟩ = baseStorage byte := by
  apply UScalar.eq_of_val_eq
  change ((byte.bv.extractLsb' 6 1).zeroExtend 64).toNat = (BitVec.ofNat 64 (byte.val / 64 % 2)).toNat
  simp [Nat.shiftRight_eq_div_pow]

private theorem extension_exact (byte : U8) : (byte &&& 128#u8 != 0#u8) = baseExtension byte := by
  obtain ⟨⟨raw⟩⟩ := byte
  change Fin 256 at raw
  fin_cases raw <;> rfl

theorem without_extension (byte : U8) :
    convert ⟨⟨byte⟩, none⟩ = ok (.Ok (metadata byte (baseStorage byte) 0#u64 0#u64 (baseExtension byte) 1#usize)) := by
  simp only [DataInformation.Insts.CoreConvertTryFromShared0DataInformationBlockDataInformationError.try_from,
    lift, bind_ok, shifted_storage, storage_exact, extension_exact,
    core.option.Option.Insts.CoreCloneClone.clone, finish_exact]

def Reading := ProductionDifeScan.PackedFields × FunctionField × DataFieldCoding

def withDif (byte : U8) (outcome : core.result.Result ProductionDifeScan.PackedFields DataInformationError) :
    core.result.Result Reading DataInformationError :=
  match outcome with
  | .Err failure => .Err failure
  | .Ok packed => .Ok (packed, functionOf byte, codingOf byte)

def observeRecord : core.result.Result DataInformation DataInformationError →
    core.result.Result Reading DataInformationError
  | .Err failure => .Err failure
  | .Ok info => .Ok
    (ProductionDifeScan.fields info.storage_number info.tariff info.device
      info.data_information_extension.isSome info.size, info.function_field, info.data_field_coding)

theorem decoded (first : ProductionDifeScan.SliceFirst) (empty : ProductionDifeScan.EmptyResidual)
    (block : DataInformationBlock) :
    convert block ⦃ result =>
      observeRecord result =
        withDif block.data_information_field.data
          (ProductionDifeScan.scan
            ((block.data_information_field_extension.map (·.val)).getD []) 0
            (ProductionDifeScan.fields (baseStorage block.data_information_field.data) 0#u64 0#u64
              (baseExtension block.data_information_field.data) 1#usize)) ⦄ := by
  rcases block with ⟨⟨byte⟩, (_ | extensions)⟩
  · rw [without_extension]
    cases more : baseExtension byte <;>
      simp [observeRecord, withDif, ProductionDifeScan.scan, metadata, spec_ok]
  simp only [convert, DataInformation.Insts.CoreConvertTryFromShared0DataInformationBlockDataInformationError.try_from,
    lift, bind_ok, shifted_storage, storage_exact, extension_exact,
    core.option.Option.Insts.CoreCloneClone.clone, DataInformationFieldExtensions.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneShared.clone, Option.map_some, Option.getD_some]
  apply spec_bind (ProductionDifeScan.scan_exact first empty extensions (baseStorage byte) 0#u64 0#u64
    (baseExtension byte) 1#usize 0#usize 0#usize rfl rfl extensions.val rfl)
  intro decoded agreement
  have agreementZero : ProductionDifeScan.observed decoded =
      ProductionDifeScan.scan extensions.val 0
        (ProductionDifeScan.fields (baseStorage byte) 0#u64 0#u64 (baseExtension byte) 1#usize) := agreement
  rw [← agreementZero]
  cases decoded with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      ProductionDifeScan.observed, withDif, observeRecord, spec_ok]
  | Ok packed =>
    rcases packed with ⟨storage, tariff, device, extension, size⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, finish_exact]
    cases extension <;>
      simp [ProductionDifeScan.observed, withDif, observeRecord, metadata, spec_ok]

#print axioms decoded

#print axioms finish_exact
#print axioms without_extension

end ProductionDifMetadata
