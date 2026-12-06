import WireManufacturerEncodeOnWireless
import WirelessMode10SetupProof

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_core
open m_bus_core.decryption m_bus_core.decryption.mode10

namespace Mode10WireIdentity

theorem setup_ready (payload : Mode10Payload) (prepared : ProofMode10)
    (identification : Array U8 4#usize) (key : Slice U8) (word : U16) (medium : U8)
    (decoded : ProductionManufacturerCode.agrees word (.Ok payload.context.manufacturer))
    (medium_eq : U8.Insts.CoreConvertFromDeviceType.from payload.context.device_type = ok medium)
    (accepted : Mode10Preflight.expected payload = ok (.Ok prepared))
    (cmac_total : ∀ block, ∃ result, proof_cmac key block = ok result) :
    ∃ (manufacturer : U16) (block : Array U8 16#usize),
      manufacturer.val = word.val % 32768 ∧
      block.val = Mode10Setup.derivation payload prepared.counter identification ∧
      (Mode10Payload.proof_setup payload prepared identification key ⦃ result =>
        match result with
        | .Err error => proof_cmac key block = ok (.Err error)
        | .Ok cipher =>
          proof_cmac key block = ok (.Ok cipher.session_key) ∧
          cipher.nonce.val = Mode10Setup.nonce payload manufacturer medium prepared.counter identification ∧
          cipher.associated_data_len.val = (Mode10Setup.associatedData payload prepared).length ∧
          cipher.associated_data.val.take cipher.associated_data_len.val = Mode10Setup.associatedData payload prepared ∧
          cipher.tag.val = prepared.tag.val ⦄) := by
  obtain ⟨manufacturer, encoded, numeric⟩ :=
    WireManufacturerEncode.decoded_roundtrip word payload.context.manufacturer decoded
  obtain ⟨block, derivation, setup⟩ :=
    Mode10Setup.setup_ready payload prepared identification key manufacturer medium encoded medium_eq accepted cmac_total
  exact ⟨manufacturer, block, numeric, derivation, setup⟩

#print axioms setup_ready

end Mode10WireIdentity
