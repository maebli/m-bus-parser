import ProductionWiredStdApplicationProof

open Aeneas Aeneas.Std Result m_bus_parser mbus_data wired_mbus_link_layer
open ProductionWiredRoot

namespace ProductionWiredPayload

def packetResult (strict : Bool) (frame : WiredFrame) (decoded : Application) :
    core.result.Result Packet MbusError :=
  match decoded with
  | .Err error => if strict then .Err (.ApplicationLayerError error)
      else .Ok ⟨frame, none, none, some error⟩
  | .Ok block => .Ok ⟨frame, some block, RootRecordSelection.selectedRecords block, none⟩

theorem payload_from_wire (wire : Slice U8) (strict : Bool) (control : U8)
    (function : m_bus_core.Function) (address : Address) (bytes : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address bytes) :
    ∃ frame body, ProductionWired.carries control function address bytes (.Ok frame) ∧
      payload frame = some body ∧ body.val = bytes ∧ parse strict wire = (do
        let decoded ← ProductionApplicationEntry.outcome body strict
        ok (packetResult strict frame decoded)) := by
  obtain ⟨decoded, linked, ran⟩ := ProductionWiredStd.application_from_wire wire strict
  rw [link] at linked
  change ProductionWired.carries control function address bytes decoded at linked
  cases decoded with
  | Err e => contradiction
  | Ok frame =>
    cases frame <;> simp only [ProductionWired.carries] at linked
    case' LongFrame f a body => refine ⟨.LongFrame f a body, body, linked, rfl, linked.2.2.2, ?_⟩
    case' ControlFrame f a body => refine ⟨.ControlFrame f a body, body, linked, rfl, linked.2.2.2, ?_⟩
    all_goals
      rw [ran]
      simp only [ProductionWiredApplication.assembled, assemble, payload, Std.bind_assoc]
      congr 1
      funext decoded
      cases decoded <;> cases strict <;> simp [packetResult, require]

theorem missing_control (wire : Slice U8) (strict : Bool) (control : U8)
    (function : m_bus_core.Function) (address : Address)
    (link : ProductionWired.predict wire.val = .payload control function address []) :
    ∃ frame, ProductionWired.carries control function address [] (.Ok frame) ∧
      parse strict wire = ok (packetResult strict frame (.Err .MissingControlInformation)) := by
  obtain ⟨frame, body, fields, _, empty, parsed⟩ := payload_from_wire wire strict control function address [] link
  simp [ProductionApplicationEntry.outcome, empty] at parsed
  exact ⟨frame, fields, parsed⟩

#print axioms payload_from_wire
#print axioms missing_control

end ProductionWiredPayload
