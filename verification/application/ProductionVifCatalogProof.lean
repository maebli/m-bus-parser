import ProductionAlternateVifProof
import SpecialHeads
import ProductionProcessedVifPredictionProof

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.value_information m_bus_application_layer.data_information
open m_bus_application_layer.data_record
open ProductionVifPrediction ProductionPrimaryVif ProductionSpecialVif

namespace ProductionAlternateVif

def expectedAlternate (selector : Option U8) : core.result.Result VifInfo DataInformationError :=
  match selector with
  | none => .Ok VifInfo.EMPTY
  | some code => .Ok (rowInfo (alternate (code.val % 128)))

theorem head_eq_expected (selector next : Option U8) :
    head_vif_info ⟨251#u8⟩ selector next = ok (expectedAlternate selector) := by
  cases selector with
  | none => exact missing_selector next
  | some code =>
    have checked := alternate_head code next
    cases ran : head_vif_info ⟨251#u8⟩ (some code) next with
    | ret result =>
      rw [ran, spec_ok] at checked
      cases result with
      | Err _ => contradiction
      | Ok info => rw [rowInfo_eq info _ checked.1 checked.2]; rfl
    | div => simp [ran] at checked
    | vis error next => rw [ran, spec_vis] at checked; exact checked.elim

#print axioms head_eq_expected

end ProductionAlternateVif

namespace ProductionVifCatalog

abbrev ExtensionRows := Option U8 → Option U8 → core.result.Result VifInfo DataInformationError

def rows (main : ExtensionRows) : HeadRows := fun byte first second =>
  if byte.val = 251 then ProductionAlternateVif.expectedAlternate first
  else if byte.val % 128 = 125 then main first second
  else match specialLabel (byte.val % 128) with
    | some label => .Ok (rowInfo ([label], [], 0))
    | none => expectedPrimary byte

theorem field_exact (main : ExtensionRows) (field : ValueInformationField) (first second : Option U8)
    (mainTable : field.data.val % 128 = 125 → proof_main_head first second = ok (main first second)) :
    head_vif_info field first second = ok (rows main field.data first second) := by
  obtain ⟨byte⟩ := field
  unfold rows
  by_cases isAlt : byte.val = 251
  · have exactByte : byte = 251#u8 := UScalar.eq_of_val_eq (by simpa using isAlt)
    subst byte
    exact ProductionAlternateVif.head_eq_expected first second
  simp only [ite_eq_right isAlt]
  by_cases isMain : byte.val % 128 = 125
  · simp only [isMain, ite_true]
    exact (ProductionVifMetadataPath.main_head_dispatch byte first second isMain).trans (mainTable isMain)
  simp only [ite_eq_right isMain]
  cases label : specialLabel (byte.val % 128) with
  | some value => exact ProductionSpecialVif.head_eq_expected byte first second value label
  | none =>
    have primary : byte.val % 128 ≤ 123 := by
      by_contra high
      have options : byte.val % 128 = 124 ∨ byte.val % 128 = 126 ∨ byte.val % 128 = 127 := by omega
      rcases options with h | h | h <;> simp [h, specialLabel] at label
    exact ProductionPrimaryVif.head_eq_expected byte first second primary isAlt

theorem complete (main : ExtensionRows)
    (mainTable : ∀ first second, proof_main_head first second = ok (main first second)) :
    HeadExact (rows main) :=
  fun field first second => field_exact main field first second fun _ => mainTable first second

theorem processed (main : ExtensionRows) (input : Slice U8) (raw : RawDataRecordHeader)
    (parsed : ProductionRecordHeaderTotal.rawHeader input = ok (.Ok raw))
    (mainTable : ∀ block, raw.value_information_block = some block →
      block.value_information.data.val % 128 = 125 → HeadAt (rows main) block) :
    ProductionProcessedHeader.process raw ⦃ result =>
      ProductionProcessedVifPrediction.observe result = ProductionProcessedVifPrediction.predict (rows main) raw ⦄ := by
  apply ProductionProcessedVifPrediction.reached input raw parsed
  intro block present
  by_cases selected : block.value_information.data.val % 128 = 125
  · exact mainTable block present selected
  · unfold HeadAt
    exact field_exact main _ _ _ fun h => (selected h).elim

theorem processed_without_main (input : Slice U8) (raw : RawDataRecordHeader)
    (parsed : ProductionRecordHeaderTotal.rawHeader input = ok (.Ok raw))
    (other : ∀ block, raw.value_information_block = some block → block.value_information.data.val % 128 ≠ 125) :
    ProductionProcessedHeader.process raw ⦃ result =>
      ProductionProcessedVifPrediction.observe result =
        ProductionProcessedVifPrediction.predict (rows (fun _ _ => .Ok VifInfo.EMPTY)) raw ⦄ :=
  processed _ input raw parsed fun block present selected => (other block present selected).elim

#print axioms field_exact
#print axioms processed
#print axioms processed_without_main

end ProductionVifCatalog
