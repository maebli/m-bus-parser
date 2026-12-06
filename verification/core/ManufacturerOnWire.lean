import OrderOnManufacturer
import ManufacturerSemantics

open Aeneas Aeneas.Std Result WP m_bus_application_layer

namespace ProductionManufacturerCode

theorem wire_code (first second : U8) (msbFirst : Bool) :
    LongTplHeader.manufacturer_from_wire (Array.make 2#usize [first, second]) msbFirst
      ⦃ out => agrees (WireManufacturerOrder.word first second msbFirst) out ⦄ := by
  rw [WireManufacturerOrder.decode_order]
  exact exact_code _

#print axioms wire_code

end ProductionManufacturerCode
