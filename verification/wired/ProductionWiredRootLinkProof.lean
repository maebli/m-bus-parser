import ProductionWiredRootProof
import WiredRootLinkProof

open Aeneas Aeneas.Std Result WP m_bus_parser mbus_data wired_mbus_link_layer
open m_bus_parser.m_bus_core

namespace ProductionWiredRoot

noncomputable def parse (strictAfl : Bool) (data : Slice U8) :
    Result (core.result.Result Packet MbusError) :=
  if strictAfl then strict data else legacy data

noncomputable def assembled (strictAfl : Bool) (decoded : core.result.Result WiredFrame FrameError) :
    Result (core.result.Result Packet MbusError) := do
  match decoded with
  | .Err error => ok (.Err (.FrameError error))
  | .Ok frame =>
    let packet ← assemble frame (parserFor strictAfl)
    ok (if strictAfl then require packet else .Ok packet)

theorem from_wire (data : Slice U8) (strictAfl : Bool) (fold : ProductionWiredChecksum.SliceFold)
    (first : m_bus_parser.core.slice.Slice.first data = ok data.val.head?)
    (last : m_bus_parser.core.slice.Slice.last data = ok data.val.getLast?) :
    ∃ decoded, (ProductionWired.predict data.val).agrees decoded ∧
      parse strictAfl data = assembled strictAfl decoded := by
  have linkChecked := ProductionWired.parse_correct fold data first last
  change link data ⦃ (ProductionWired.predict data.val).agrees ⦄ at linkChecked
  cases returned : link data with
  | div => simp [returned] at linkChecked
  | vis _ _ => simp [returned] at linkChecked
  | ret decoded =>
    refine ⟨decoded, by simpa [returned, spec_ok] using linkChecked, ?_⟩
    cases strictAfl
    · cases decoded <;> simp [parse, legacy_exact, outcome, assembled, returned]
    · cases decoded <;> simp [parse, strict_exact, outcome, assembled, returned]

theorem link_error_exact (data : Slice U8) (strictAfl : Bool) (error : FrameError)
    (fold : ProductionWiredChecksum.SliceFold)
    (first : m_bus_parser.core.slice.Slice.first data = ok data.val.head?)
    (last : m_bus_parser.core.slice.Slice.last data = ok data.val.getLast?) :
    parse strictAfl data = ok (.Err (.FrameError error)) ↔
      (ProductionWired.predict data.val).agrees (.Err error) := by
  obtain ⟨decoded, specified, run⟩ := from_wire data strictAfl fold first last
  rw [run]
  cases kind : ProductionWired.predict data.val with
  | exact expected =>
    rw [kind] at specified
    change decoded = expected at specified
    subst decoded
    cases expected with
    | Err actual =>
      simp [assembled, ProductionWired.Prediction.agrees]
      exact eq_comm
    | Ok frame =>
      simp only [assembled, ProductionWired.Prediction.agrees]
      cases assemble frame (parserFor strictAfl) with
      | div => simp
      | vis _ _ => simp
      | ret packet =>
        cases strictAfl
        · simp
        · cases app : packet.application_error <;> simp [require, app]
  | payload control function address payload =>
    rw [kind] at specified
    change ProductionWired.carries control function address payload decoded at specified
    cases decoded with
    | Err actual => simp [ProductionWired.carries] at specified
    | Ok frame =>
      simp only [assembled, ProductionWired.Prediction.agrees, ProductionWired.carries]
      cases assemble frame (parserFor strictAfl) with
      | div => simp
      | vis _ _ => simp
      | ret packet =>
        cases strictAfl
        · simp
        · cases app : packet.application_error <;> simp [require, app]

#print axioms from_wire
#print axioms link_error_exact

end ProductionWiredRoot
