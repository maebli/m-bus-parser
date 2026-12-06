import ProductionBcdVariableOrderProof
import ProductionBcdFastProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.data_information m_bus_application_layer.variable_user_data

namespace ProductionBcd

def headerOrder (header : Option LongTplHeader) : Bool := header.any (·.lsb_order)

theorem public_order (coding : DataFieldCoding) (input : Slice U8) (header : Option LongTplHeader) :
    coding.parse input header = coding.parse_with_order input (headerOrder header) := by
  cases header <;> simp [DataFieldCoding.parse, headerOrder, core.option.Option.is_some_and,
    DataFieldCoding.parse.closure.Insts.CoreOpsFunctionFnOnceTupleShared1LongTplHeaderBool.call_once]

theorem fixed_correct (coding : DataFieldCoding) (digits : Usize) (input : Slice U8)
    (header : Option LongTplHeader) (fixed : fixedDigits coding = some digits) :
    coding.parse input header ⦃ fastAgrees input.val (headerOrder header) (digits.val / 2) 1 ⦄ := by
  rw [public_order]
  exact fixed_ordered coding digits input (headerOrder header) fixed

theorem variable_correct (input : Slice U8) (header : Option LongTplHeader) (byte : U8)
    (first : input.val.head? = some byte)
    (bcd : 192 ≤ byte.val ∧ byte.val ≤ 201 ∨ 208 ≤ byte.val ∧ byte.val ≤ 217) :
    DataFieldCoding.parse .VariableLength input header ⦃ out =>
      if byte.val ≤ 201 then variableAgrees input.val (byte.val - 192) 1#i32 (headerOrder header) out
      else variableAgrees input.val (byte.val - 208) (-1)#i32 (headerOrder header) out ⦄ := by
  rw [public_order]
  exact variable_ordered input _ byte first bcd

theorem missing_variable (input : Slice U8) (header : Option LongTplHeader) (empty : input.val = []) :
    DataFieldCoding.parse .VariableLength input header = ok (.Err .InsufficientData) := by
  rw [public_order]
  exact missing_variable_ordered input _ empty

#print axioms variable_correct
#print axioms fixed_correct
end ProductionBcd
