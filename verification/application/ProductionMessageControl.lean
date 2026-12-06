import ProductionWireControlProof
import MessageExactOnWired

open m_bus_parser Aeneas Aeneas.Std Result m_bus_application_layer application_message
open ProductionWireControl ProductionWiredMessageExact

namespace ProductionMessageControl

def wireRoute (byte : U8) (length : Nat) : Option (ApplicationProtocol × U8) :=
  if byte = 0x90#u8 then none else (bodyChoice byte.val length).bind protocolRoute

theorem identifies (body : Slice U8) (byte : U8) (protocol : ApplicationProtocol) (width : U8)
    (row : wireRoute byte body.val.length = some (protocol, width)) :
    ∃ information, ProductionApplicationEntry.controlOutcome body byte = ok (.Ok information) ∧
      protocolRoute information = some (protocol, width) := by
  unfold wireRoute at row
  split at row
  · contradiction
  cases choice : bodyChoice byte.val body.val.length with
  | none => simp [choice] at row
  | some information =>
    refine ⟨information, ?_, by simpa [choice] using row⟩
    rw [control_at_body, choice]
    rfl

theorem parsed (body : Slice U8) (strict : Bool) (ci : U8) (tail : List U8)
    (protocol : ApplicationProtocol) (width : U8) (bytes : body.val = ci :: tail)
    (row : wireRoute ci (tail.length + 1) = some (protocol, width)) :
    (if strict then parse_application_layer_strict_afl body else parse_application_layer body) =
      message body ci protocol width := by
  have ordinary : ci ≠ 0x90#u8 := by
    intro marker
    simp [wireRoute, marker] at row
  obtain ⟨info, selected, routed⟩ := identifies body ci protocol width (by simpa [bytes] using row)
  obtain ⟨_, _, result, decoded⟩ := application_exact body strict ci tail info bytes ordinary selected (by simp [routed])
  rw [routed] at result
  cases result
  exact decoded

#print axioms parsed

end ProductionMessageControl
