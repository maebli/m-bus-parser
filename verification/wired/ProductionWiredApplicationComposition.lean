import ProductionWiredRootLinkProof
import WiredProductionApplicationEntryProof

open Aeneas Aeneas.Std Result m_bus_parser mbus_data wired_mbus_link_layer
open ProductionWiredRoot

namespace ProductionWiredApplication

abbrev FirstLaw := ∀ data, ProductionApplicationEntry.FirstLaw data
abbrev AuthMarkerLaw := ∀ data, ProductionApplicationEntry.AuthMarkerLaw data

noncomputable def assembled (strictAfl : Bool) (decoded : core.result.Result WiredFrame m_bus_core.FrameError) :
    Result (core.result.Result Packet MbusError) := do
  match decoded with
  | .Err error => ok (.Err (.FrameError error))
  | .Ok frame =>
    let packet ← assemble frame (fun body => ProductionApplicationEntry.outcome body strictAfl)
    ok (if strictAfl then require packet else .Ok packet)

noncomputable def outcome (data : Slice U8) (strictAfl : Bool) :
    Result (core.result.Result Packet MbusError) := do
  let decoded ← link data
  assembled strictAfl decoded

private theorem parser_eq (strictAfl : Bool) (first : FirstLaw) (marker : AuthMarkerLaw) :
    parserFor strictAfl = fun body => ProductionApplicationEntry.outcome body strictAfl := by
  funext body
  cases strictAfl
  · exact ProductionApplicationEntry.compatible_exact body (first body) (marker body)
  · exact ProductionApplicationEntry.strict_afl_exact body (first body) (marker body)

theorem legacy_exact (data : Slice U8) (first : FirstLaw) (marker : AuthMarkerLaw) :
    legacy data = outcome data false := by
  rw [ProductionWiredRoot.legacy_exact]
  unfold ProductionWiredRoot.outcome outcome assembled
  rw [parser_eq false first marker]
  rfl

theorem strict_exact (data : Slice U8) (first : FirstLaw) (marker : AuthMarkerLaw) :
    strict data = outcome data true := by
  rw [ProductionWiredRoot.strict_exact]
  unfold ProductionWiredRoot.outcome outcome assembled
  rw [parser_eq true first marker]
  rfl

theorem from_wire (data : Slice U8) (strictAfl : Bool) (fold : ProductionWiredChecksum.SliceFold)
    (first : FirstLaw) (marker : AuthMarkerLaw)
    (last : m_bus_parser.core.slice.Slice.last data = ok data.val.getLast?) :
    ∃ decoded, (ProductionWired.predict data.val).agrees decoded ∧
      parse strictAfl data = assembled strictAfl decoded := by
  obtain ⟨decoded, linked, result⟩ := ProductionWiredRoot.from_wire data strictAfl fold (first data) last
  refine ⟨decoded, linked, ?_⟩
  rw [result]
  unfold ProductionWiredRoot.assembled assembled
  rw [parser_eq strictAfl first marker]
  rfl

#print axioms from_wire

#print axioms legacy_exact
#print axioms strict_exact

end ProductionWiredApplication
