import OmsCiProfile

namespace OmsCiTable

inductive Service where
  | resetOrSelect | deviceSelection | requestSelection | selectedApplication
  | meterCommand | meterResponse | wirelessResponse
  | tls | dlms | sml | clockSync | applicationError | alarm
  | transportOnly | networkManagement | imageTransfer | securityTransfer
  | extendedLink | authentication | adaptation
  | setBaud (rate : Nat) | legacyHash (procedure : Nat)
  deriving DecidableEq, Repr

inductive Header where
  | transport (bytes : Nat)
  | extendedLink (bytes : Nat)
  | authentication
  | adaptation
  deriving DecidableEq, Repr

abbrev ServiceHeader := Service × Header

def service (code : Nat) : Option ServiceHeader :=
  match code with
  | 0x50 => some (.resetOrSelect, .transport 0)
  | 0x53 => some (.resetOrSelect, .transport 12)
  | 0x57 => some (.resetOrSelect, .transport 4)
  | 0x51 => some (.meterCommand, .transport 0)
  | 0x5A => some (.meterCommand, .transport 4)
  | 0x5B => some (.meterCommand, .transport 12)
  | 0x72 => some (.meterResponse, .transport 12)
  | 0x7A => some (.wirelessResponse, .transport 4)
  | 0x52 => some (.deviceSelection, .transport 0)
  | 0x54 => some (.requestSelection, .transport 0)
  | 0x55 => some (.requestSelection, .transport 12)
  | 0x56 => some (.requestSelection, .transport 4)
  | 0x66 => some (.selectedApplication, .transport 0)
  | 0x67 => some (.selectedApplication, .transport 4)
  | 0x68 => some (.selectedApplication, .transport 12)
  | 0x5F | 0x9F => some (.tls, .transport 12)
  | 0x9E => some (.tls, .transport 4)
  | 0x60 | 0x7C => some (.dlms, .transport 12)
  | 0x61 | 0x7D => some (.dlms, .transport 4)
  | 0x64 | 0x7E => some (.sml, .transport 12)
  | 0x65 | 0x7F => some (.sml, .transport 4)
  | 0x62 => some (.clockSync, .transport 4)
  | 0x6C => some (.clockSync, .transport 12)
  | 0x6D => some (.clockSync, .transport 12)
  | 0x6E => some (.applicationError, .transport 4)
  | 0x6F => some (.applicationError, .transport 12)
  | 0x70 => some (.applicationError, .transport 0)
  | 0x71 => some (.alarm, .transport 0)
  | 0x74 => some (.alarm, .transport 4)
  | 0x75 => some (.alarm, .transport 12)
  | 0x80 | 0x8B => some (.transportOnly, .transport 12)
  | 0x8A | 0x93 => some (.transportOnly, .transport 4)
  | 0x82 | 0x87 => some (.networkManagement, .transport 12)
  | 0x88 | 0x92 => some (.networkManagement, .transport 4)
  | 0x8C => some (.extendedLink, .extendedLink 2)
  | 0x8E => some (.extendedLink, .extendedLink 10)
  | 0x90 => some (.authentication, .authentication)
  | 0xB8 => some (.setBaud 300, .transport 0)
  | 0xBB => some (.setBaud 2400, .transport 0)
  | 0xBD => some (.setBaud 9600, .transport 0)
  | 0xBE => some (.setBaud 19200, .transport 0)
  | 0xBF => some (.setBaud 38400, .transport 0)
  | 0xC0 | 0xC2 => some (.imageTransfer, .transport 12)
  | 0xC1 | 0xC7 => some (.imageTransfer, .transport 4)
  | 0xC3 | 0xC5 => some (.securityTransfer, .transport 12)
  | 0xC4 | 0xC6 => some (.securityTransfer, .transport 4)
  | 0xCF => some (.adaptation, .adaptation)
  | _ => none

set_option maxRecDepth 4096 in
theorem rows : (List.range 256).filter (fun code => (service code).isSome) = table1 := by decide

end OmsCiTable
