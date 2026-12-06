import ProductionTypeCRecord

open Aeneas Aeneas.Std Result
open m_bus_application_layer m_bus_application_layer.data_record
open m_bus_application_layer.value_information

set_option linter.unusedSimpArgs false

namespace ProductionUnsignedSelector

def mainCodes : List Nat :=
  [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 28, 29, 32, 33,
   34, 35, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 60, 61, 62, 63, 99,
   100, 102, 103, 104, 105, 106, 107, 116, 117]

def fromSelectors (first second : Option U8) : Bool :=
  match first with
  | none => false
  | some byte =>
    if byte = (⟨253#8⟩ : U8) then
      match second with
      | none => false
      | some byte =>
        match byte &&& 127#u8 with
        | ⟨2#8⟩ | ⟨3#8⟩ => true
        | _ => false
    else decide ((byte &&& 127#u8).val ∈ mainCodes)

def expected (raw : RawDataRecordHeader) : Bool :=
  match raw.value_information_block with
  | none => false
  | some block =>
    if block.value_information.data != 253#u8 then false
    else
      match block.value_information_extension with
      | none => false
      | some vife => fromSelectors vife.val[0]? vife.val[1]?

private theorem first_bytes (extensions : ValueInformationFieldExtensions) (index : Usize) :
    extensions.proof_unsigned_selector index = ok extensions.val[index.val]? := by
  by_cases bound : extensions.val.length ≤ index.val
  · have missing : extensions.val[index.val]? = none := List.getElem?_eq_none bound
    simp [ValueInformationFieldExtensions.proof_unsigned_selector, Slice.len, UScalar.le_equiv,
      bound]
  · have present : index.val < extensions.val.length := by omega
    simp [ValueInformationFieldExtensions.proof_unsigned_selector, Slice.len, UScalar.le_equiv,
      bound, Slice.index_usize, List.getElem?_eq_getElem present]

theorem selector_exact (raw : RawDataRecordHeader) :
    raw.uses_unsigned_integers = ok (expected raw) := by
  rcases raw with ⟨dib, ⟨⟩ | vib⟩
  · simp [RawDataRecordHeader.uses_unsigned_integers, core.option.Option.as_ref, expected]
  rcases vib with ⟨field, ⟨⟩ | bytes, plaintext⟩
  · simp [RawDataRecordHeader.uses_unsigned_integers, core.option.Option.as_ref, expected]
  by_cases primary : field.data.val = 253
  swap
  · simp [RawDataRecordHeader.uses_unsigned_integers, core.option.Option.as_ref, expected, primary]
  simp [RawDataRecordHeader.uses_unsigned_integers, core.option.Option.as_ref, expected, first_bytes,
    primary]
  cases first : bytes.val[0]? with
  | none => rfl
  | some byte =>
    simp only [fromSelectors]
    split
    · cases bytes.val[1]? with
      | none => rfl
      | some _ =>
        simp only [lift, bind_tc_ok, bind_ok]
        split <;> simp_all
    · rename_i _ no
      simp only [lift, bind_tc_ok, bind_ok, ite_eq_right no]
      apply congrArg ok
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        UScalar.le_equiv, mainCodes, List.mem_cons, List.not_mem_nil, or_false]
      omega

#print axioms selector_exact

end ProductionUnsignedSelector
