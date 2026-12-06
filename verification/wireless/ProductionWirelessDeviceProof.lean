import ProductionWireless

open Aeneas Aeneas.Std Result WP wireless_mbus_link_layer wireless_mbus_link_layer.m_bus_core

namespace ProductionWirelessDevice

attribute [local cbv_eval] Aeneas.Std.bind_ok Aeneas.Std.Result.match.ok

private def returned {α : Type} (output : Result α) : Bool :=
  match output.match with
  | .ok _ => true
  | _ => false

private def checkedByte (i : Fin 256) : U8 :=
  U8.ofNat i.val (by change i.val ≤ 255; omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem every_byte : ∀ i : Fin 256,
    returned (DeviceType.Insts.CoreConvertFromU8.from (checkedByte i)) = true := by
  apply of_decide_eq_true
  cbv

theorem device_total (byte : U8) :
    ∃ result, DeviceType.Insts.CoreConvertFromU8.from byte = ok result := by
  have test := every_byte ⟨byte.val, by scalar_tac⟩
  have same : checkedByte ⟨byte.val, by scalar_tac⟩ = byte :=
    UScalar.eq_of_val_eq (by simp [checkedByte])
  rw [same] at test
  cases output : DeviceType.Insts.CoreConvertFromU8.from byte with
  | ret result => exact ⟨result, rfl⟩
  | div => simp [returned, output] at test
  | vis _ _ => simp [returned, output] at test

#print axioms device_total

end ProductionWirelessDevice
