import ApplicationEntry

open Aeneas Aeneas.Std Result WP m_bus_application_layer

namespace OmsShortTransport

private theorem statusMask : m_bus_application_layer._.InternalBitFlags.all.ALL ⦃ value => value = 255#u8 ⦄ := by
  simp [m_bus_application_layer._.InternalBitFlags.all.ALL, StatusField.Insts.BitflagsTraitsFlagsU8.FLAGS,
    m_bus_application_layer._.StatusField.from_bits_retain, m_bus_application_layer._.InternalBitFlags.from_bits_retain,
    bitflags.traits.Flag.new, bitflags.traits.Flag.impl.value, m_bus_application_layer._.StatusField.bits,
    m_bus_application_layer._.InternalBitFlags.bits, lift, global_simps]
  repeat' step
  simp_all [Array.make, Array.to_slice]
  decide

theorem status_preserved (byte : U8) :
    m_bus_application_layer._.StatusField.from_bits_truncate byte ⦃ value => value = byte ⦄ := by
  unfold m_bus_application_layer._.StatusField.from_bits_truncate
    m_bus_application_layer._.InternalBitFlags.from_bits_truncate m_bus_application_layer._.InternalBitFlags.all
  simp [lift]
  apply spec_bind statusMask
  rintro _ rfl
  simp [spec_ok, UScalar.eq_equiv]

end OmsShortTransport
