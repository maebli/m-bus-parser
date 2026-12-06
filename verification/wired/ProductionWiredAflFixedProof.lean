import ProductionAflFixedReturnProof
import ProductionWiredAflProof
import WiredAflFixedSemanticProof

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data wired_mbus_link_layer m_bus_application_layer
open m_bus_core ProductionWiredRoot ProductionFixedResponse

namespace ProductionWiredAflFixed

theorem from_wire (wire : Slice U8) (strict : Bool) (control : U8) (function : Function)
    (address : Address) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (0x90#u8 :: tail)) :
    ∃ frame body,
      ProductionWired.carries control function address (0x90#u8 :: tail) (.Ok frame) ∧
      payload frame = some body ∧ body.val = 0x90#u8 :: tail ∧
      ∀ fields ci nestedTail,
        ProductionAflNested.header body strict = .Ok fields →
        fields.transport = ci :: nestedTail →
        Supported ci →
        ∃ application, agrees ci (ProductionAflNested.transportSlice fields.transport) nestedTail application ∧
          parse strict wire = ok (ProductionWiredPayload.packetResult strict frame application) := by
  obtain ⟨frame, body, fields, hasBody, bytes, ran⟩ :=
    ProductionWiredAfl.nested_from_wire wire strict control function address tail link
  refine ⟨frame, body, fields, hasBody, bytes, ?_⟩
  intro header ci nestedTail accepted transport supported
  let input := ProductionAflNested.transportSlice header.transport
  have inner : input.val = ci :: nestedTail :=
    (ProductionAflNested.accepted_transport_bytes body strict header accepted).trans transport
  have ordinary : ci ≠ 0x90#u8 := by rcases supported with rfl | rfl <;> decide
  have total := fixed_total body input strict ci nestedTail supported inner
  have routed := ProductionAflNested.inner_exact input strict ci (by simp [inner]) ordinary
  rw [ProductionAflNested.outcome, accepted] at ran
  simp only at ran
  rw [← routed] at ran
  obtain ⟨application, run, agreement⟩ := evaluated total
  refine ⟨application, agreement, ?_⟩
  have same : (do
      let result ← UserDataBlock.parse input strict
      match result with
      | .Err error => ok (.Err error)
      | .Ok block => ok (ProductionAflFinish.attach body block)) =
      (do let nested ← UserDataBlock.parse input strict; ok (finish body nested)) := by
    congr 1
    funext nested
    cases nested <;> rfl
  let pack := fun (program : Result Application) => do
    let decoded ← program
    ok (ProductionWiredPayload.packetResult strict frame decoded)
  have joined := ran.trans (congrArg pack (same.trans run))
  simpa [pack, bind_tc_ok] using joined

#print axioms from_wire

end ProductionWiredAflFixed
