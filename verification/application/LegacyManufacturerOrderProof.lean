import LongTransportEntryProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.m_bus_core

namespace LegacyManufacturerOrder

def wireHeader (mode2 : Bool) : List U8 :=
  (if mode2 then [0x76#u8, 0x12#u8, 0x34#u8, 0x56#u8, 0x78#u8, 0x40#u8, 0x24#u8]
   else [0x72#u8, 0x78#u8, 0x56#u8, 0x34#u8, 0x12#u8, 0x24#u8, 0x40#u8]) ++
    [1#u8, 7#u8, 0x55#u8, 0#u8, 0#u8, 0#u8]

def manufacturerMatches (mode2 : Bool) :
    core.result.Result ManufacturerCode ApplicationLayerError → Prop
  | .Ok code => mode2 = false ∧ code.code.val = ['P', 'A', 'D']
  | .Err error => mode2 = true ∧ error = .InvalidManufacturerCode 0x2440#u16

private theorem pad {result : core.result.Result ManufacturerCode ApplicationLayerError}
    (known : PackedManufacturer.hasCode 0x4024#u16 result) :
    manufacturerMatches false result := by
  cases result with
  | Err e =>
    cases e <;> simp [PackedManufacturer.hasCode, PackedManufacturer.fields,
      PackedManufacturer.letterField] at known
  | Ok code =>
    exact ⟨rfl, known.2⟩

private theorem reversedPad {result : core.result.Result ManufacturerCode ApplicationLayerError}
    (known : PackedManufacturer.hasCode 0x2440#u16 result) :
    manufacturerMatches true result := by
  cases result with
  | Err e =>
    cases e <;> simp_all [PackedManufacturer.hasCode, manufacturerMatches]
  | Ok code =>
    have zero := known.1 0 (by decide)
    simp [PackedManufacturer.letterField] at zero

theorem variable_header_meter_identity (mode2 strict : Bool) (input : Slice U8) (tail : List U8)
    (wire : input.val = wireHeader mode2 ++ tail) :
    ∃ header : LongTplHeader,
      UserDataBlock.parse input strict = ok (.Ok (.VariableDataStructureWithLongTplHeader
        none none header (input.drop 13#usize))) ∧
      header.identification_number.number.val = 12345678 ∧
      manufacturerMatches mode2 header.manufacturer := by
  cases mode2
  · obtain ⟨header, parsed, id, manufacturer, _⟩ :=
      OmsLongTransport.complete_header_accepted input (.response false) strict
        0x78#u8 0x56#u8 0x34#u8 0x12#u8 0x24#u8 0x40#u8
        1#u8 7#u8 0x55#u8 0#u8 0#u8 0#u8 tail 12345678 wire (by decide)
    exact ⟨header, parsed, id, pad manufacturer⟩
  · obtain ⟨header, parsed, id, manufacturer, _⟩ :=
      OmsLongTransport.complete_header_accepted input (.response true) strict
        0x12#u8 0x34#u8 0x56#u8 0x78#u8 0x40#u8 0x24#u8
        1#u8 7#u8 0x55#u8 0#u8 0#u8 0#u8 tail 12345678 wire (by decide)
    exact ⟨header, parsed, id, reversedPad manufacturer⟩

#print axioms variable_header_meter_identity

end LegacyManufacturerOrder
