import FormatA

open Aeneas Aeneas.Std Result WP wireless_mbus_link_layer wireless_mbus_link_layer.m_bus_core

set_option maxHeartbeats 4000000 in
theorem wireless_device_total (byte : U8) :
    DeviceType.Insts.CoreConvertFromU8.from byte ⦃ item =>
      DeviceType.Insts.CoreConvertFromU8.from byte = ok item ⦄ := by
  generalize h : DeviceType.Insts.CoreConvertFromU8.from byte = result
  have model := h.symm
  unfold DeviceType.Insts.CoreConvertFromU8.from at model
  split at model
  all_goals try (solve | simp only [model, spec_ok])
  repeat' first
    | (solve | simp only [model, spec_ok])
    | split at model

#print axioms wireless_device_total
