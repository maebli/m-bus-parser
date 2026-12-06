import EllFormatTwoEntryProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer

namespace EllFormatTwoEntry

theorem compatible_public (data : Slice U8) (tail : List U8) (wire : data.val = 0x8D#u8 :: tail) :
    parse_application_layer data ⦃ agrees tail ⦄ :=
  compatible data tail wire

#print axioms compatible_public

end EllFormatTwoEntry
