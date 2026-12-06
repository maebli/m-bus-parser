import ProductionConsumption
open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_record m_bus_application_layer.data_information

namespace ProductionHeaderSize

theorem bind_returned {α β : Type} {act : Result α} {thenAct : α → Result β} {val : β}
    (returned : Std.bind act thenAct = ok val) : ∃ x, act = ok x ∧ thenAct x = ok val := by
  cases act with
  | ret x => exact ⟨x, rfl, by simpa using returned⟩
  | vis effect continuation => simp at returned
  | div => simp at returned

private theorem returned_sum {left right total : Usize} (sum : left + right = ok total) :
    total.val = left.val + right.val := by
  have exactSum := UScalar.add_equiv left right
  rw [sum] at exactSum
  simpa using exactSum.2.1

theorem positive_header_size (raw : RawDataRecordHeader) (size : Usize)
    (returned : raw.get_size = ok size) : 0 < size.val := by
  unfold RawDataRecordHeader.get_size at returned
  obtain ⟨dif, difReturned, remaining⟩ := bind_returned returned
  have positive : 0 < dif.val := by
    unfold DataInformationBlock.get_size at difReturned
    cases ext : raw.data_information_block.data_information_field_extension with
    | none =>
      have exactSize : 1#usize = dif := by
        simpa [core.option.Option.as_ref, ext] using difReturned
      rw [← exactSize]
      decide
    | some bytes =>
      simp only [core.option.Option.as_ref, ext, bind_ok] at difReturned
      obtain ⟨digits, _, added⟩ := bind_returned difReturned
      have total := returned_sum added
      have one : (1#usize).val = 1 := rfl
      omega
  cases vif : raw.value_information_block with
  | none =>
    have exactSize : dif = size := by simpa [vif] using remaining
    simpa [← exactSize] using positive
  | some vib =>
    simp only [vif] at remaining
    obtain ⟨value, _, added⟩ := bind_returned remaining
    have exactSize := returned_sum added
    omega

#print axioms positive_header_size

end ProductionHeaderSize
