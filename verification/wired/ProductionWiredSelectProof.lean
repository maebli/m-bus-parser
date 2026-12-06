import ProductionWiredPayloadProof
import WiredSelectApplicationProof

open m_bus_parser Aeneas Aeneas.Std Result mbus_data wired_mbus_link_layer m_bus_application_layer m_bus_core
open ProductionWiredRoot

namespace ProductionWiredSelect

private theorem from_application (wire : Slice U8) (strict : Bool) (control : U8)
    (function : Function) (address : Address) (bytes : List U8) (result : Application)
    (link : ProductionWired.predict wire.val = .payload control function address bytes)
    (decoded : ∀ body : Slice U8, body.val = bytes → UserDataBlock.parse body strict = ok result) :
    ∃ frame, ProductionWired.carries control function address bytes (.Ok frame) ∧
      parse strict wire = ok (ProductionWiredPayload.packetResult strict frame result) := by
  obtain ⟨frame, body, fields, _, source, parsed⟩ :=
    ProductionWiredPayload.payload_from_wire wire strict control function address bytes link
  have exactResult := decoded body source
  rw [ProductionPublicDispatch.exact] at exactResult
  exact ⟨frame, fields, by simpa [exactResult] using parsed⟩

theorem length_error (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8) (length : Usize)
    (size : (0x52#u8 :: tail).length = length.val) (wrong : tail.length ≠ 8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x52#u8 :: tail)) :
    ∃ frame, ProductionWired.carries control function address (0x52#u8 :: tail) (.Ok frame) ∧
      parse strict wire = ok (ProductionWiredPayload.packetResult strict frame (.Err (.InvalidDataLength 9#usize length))) := by
  apply from_application _ _ _ _ _ _ _ link
  intro body source
  have bound : body.len = length := UScalar.eq_of_val_eq (by simpa [Slice.len, source] using size)
  rw [← bound]
  apply ProductionSelect.length_error body strict tail source
  simp [source, wrong]

theorem mask_exact (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (a b c d m0 m1 version device : U8)
    (link : ProductionWired.predict wire.val = .payload control function address [0x52#u8, a, b, c, d, m0, m1, version, device]) :
    ∃ frame, ProductionWired.carries control function address [0x52#u8, a, b, c, d, m0, m1, version, device] (.Ok frame) ∧
      parse strict wire = ok (.Ok ⟨frame, some (.SelectSlave ⟨Array.make 4#usize [a, b, c, d],
        Array.make 2#usize [m0, m1], version, device⟩), none, none⟩) := by
  apply from_application _ _ _ _ _ _ (.Ok (.SelectSlave _)) link
  intro body source
  exact ProductionSelect.mask_exact body strict a b c d m0 m1 version device source

#print axioms length_error
#print axioms mask_exact

end ProductionWiredSelect
