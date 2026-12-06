import ProductManufacturer
import WireBytes

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.m_bus_core

namespace WireManufacturerOrder

def word (first second : U8) (msbFirst : Bool) : U16 :=
  if msbFirst then core.num.U16.from_be_bytes (Array.make 2#usize [first, second])
  else core.num.U16.from_le_bytes (Array.make 2#usize [first, second])

theorem decode_order (first second : U8) (msbFirst : Bool) :
    LongTplHeader.manufacturer_from_wire (Array.make 2#usize [first, second]) msbFirst =
      ManufacturerCode.from_id (word first second msbFirst) := by
  cases msbFirst <;> simp [LongTplHeader.manufacturer_from_wire, word]

theorem word_value (first second : U8) (msbFirst : Bool) :
    (word first second msbFirst).val =
      if msbFirst then second.val + 256 * first.val else first.val + 256 * second.val := by
  cases msbFirst with
  | false => simpa [word, lift, spec_ok] using WireBytes.littleEndianWord first second
  | true =>
    have reversed : word first second true = word second first false := rfl
    rw [reversed]
    simpa [word, lift, spec_ok] using WireBytes.littleEndianWord second first

theorem equivalent_wire_orders (first second : U8) :
    LongTplHeader.manufacturer_from_wire (Array.make 2#usize [first, second]) true =
      LongTplHeader.manufacturer_from_wire (Array.make 2#usize [second, first]) false := by
  rw [decode_order, decode_order]
  rfl

#print axioms word_value
#print axioms decode_order
#print axioms equivalent_wire_orders

end WireManufacturerOrder
