import ProductionWirelessRootProof
import RootProductionWirelessDispatchProof
import RootExtendedLinkProof

open Aeneas Aeneas.Std Result WP m_bus_parser mbus_data
open m_bus_parser.wireless_mbus_link_layer
open m_bus_parser.m_bus_application_layer.extended_link_layer

namespace ProductionWirelessRootDispatch

noncomputable abbrev assemblyFromWire := ProductionWirelessDispatch.assemblyWith
  (fun data format => ok (ExtendedLinkProof.expected format data.val))

noncomputable abbrev outcomeFromWire := ProductionWirelessDispatch.outcomeWith assemblyFromWire

private theorem outcome_exact (decoded : Result (core.result.Result WirelessFrame FrameError))
    (strict : Bool) :
    ProductionWirelessDispatch.outcome decoded strict = outcomeFromWire decoded strict := by
  have parserExact : ExtendedLinkLayer.parse =
      fun data format => ok (ExtendedLinkProof.expected format data.val) :=
    funext fun data => funext (ExtendedLinkProof.parse_exact data)
  unfold ProductionWirelessDispatch.outcome ProductionWirelessDispatch.assembly outcomeFromWire assemblyFromWire
  rw [parserExact]

theorem from_wire (data : Slice U8) (detectCrc : Bool)
    (first : m_bus_parser.core.slice.Slice.first data = ok data.val.head?)
    (convert : ProductionWireless.OptionLaw)
    (crcSupport : detectCrc = true → ProductionWireless.ThenSomeLaw ∧
      m_bus_parser.core.intrinsics.assume true = ok ()) :
    ∃ decoded, ProductionWireless.frameOutcome data detectCrc decoded ∧
      ProductionWirelessRoot.parse detectCrc data = outcomeFromWire (ok decoded) false := by
  have admitted := ProductionWirelessRoot.linked data detectCrc first convert crcSupport
  cases output : ProductionWirelessRoot.link detectCrc data with
  | vis _ _ => simp [output] at admitted
  | div => simp [output] at admitted
  | ret decoded =>
    refine ⟨decoded, ?_, ?_⟩
    · simpa [output, spec_ok] using admitted
    · cases detectCrc
      · change ProductionWirelessDispatch.crcFree data = _
        rw [ProductionWirelessDispatch.crc_free_exact, outcome_exact]
        exact congrArg (fun result => outcomeFromWire result false) output
      · change ProductionWirelessDispatch.legacy data = _
        rw [ProductionWirelessDispatch.legacy_exact, outcome_exact]
        exact congrArg (fun result => outcomeFromWire result false) output

theorem strict_afl_from_wire (data : Slice U8)
    (first : m_bus_parser.core.slice.Slice.first data = ok data.val.head?)
    (convert : ProductionWireless.OptionLaw) (law : ProductionWireless.ThenSomeLaw)
    (assumeTrue : m_bus_parser.core.intrinsics.assume true = ok ()) :
    ∃ decoded, ProductionWireless.frameOutcome data true decoded ∧
      ProductionWirelessDispatch.strict data = outcomeFromWire (ok decoded) true := by
  have admitted := ProductionWirelessRoot.linked data true first convert (fun _ => ⟨law, assumeTrue⟩)
  cases output : ProductionWirelessRoot.link true data with
  | vis _ _ => simp [output] at admitted
  | div => simp [output] at admitted
  | ret decoded =>
    refine ⟨decoded, ?_, ?_⟩
    · simpa [output, spec_ok] using admitted
    · rw [ProductionWirelessDispatch.strict_exact, outcome_exact]
      exact congrArg (fun result => outcomeFromWire result true) output

#print axioms from_wire
#print axioms strict_afl_from_wire

end ProductionWirelessRootDispatch
