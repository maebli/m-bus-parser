import RootProductionRootAssemblyProof
import RootProductionWirelessProof

open Aeneas Aeneas.Std Result WP m_bus_parser mbus_data
open m_bus_parser.wireless_mbus_link_layer

namespace ProductionWirelessRoot

noncomputable def parse (detectCrc : Bool) (data : Slice U8) :
    Result (core.result.Result (MbusData WirelessFrame) MbusError) :=
  if detectCrc then ProductionRootAssembly.legacy data else ProductionRootAssembly.crcFree data

noncomputable def link (detectCrc : Bool) (data : Slice U8) :
    Result (core.result.Result WirelessFrame FrameError) :=
  if detectCrc then ProductionRootAssembly.linkLegacy data else WirelessFrame.from_crc_free data

noncomputable abbrev assemble := MbusDataAWirelessFrame.from_wireless_frame

theorem forwards_exactly (data : Slice U8) (detectCrc : Bool) :
    parse detectCrc data = ProductionRootAssembly.wirelessOutcome (link detectCrc data) assemble := by
  cases detectCrc
  · exact ProductionRootAssembly.wireless_crc_free data
  · exact ProductionRootAssembly.wireless_legacy data

theorem linked (data : Slice U8) (detectCrc : Bool)
    (first : m_bus_parser.core.slice.Slice.first data = ok data.val.head?)
    (convert : ProductionWireless.OptionLaw)
    (crcSupport : detectCrc = true → ProductionWireless.ThenSomeLaw ∧
      m_bus_parser.core.intrinsics.assume true = ok ()) :
    link detectCrc data ⦃ ProductionWireless.frameOutcome data detectCrc ⦄ := by
  cases detectCrc
  · exact ProductionWireless.crc_free_from_wire data first convert
  · obtain ⟨law, assumeTrue⟩ := crcSupport rfl
    exact ProductionWireless.compatible_from_wire data first convert law assumeTrue

theorem from_wire (data : Slice U8) (detectCrc : Bool)
    (first : m_bus_parser.core.slice.Slice.first data = ok data.val.head?)
    (convert : ProductionWireless.OptionLaw)
    (crcSupport : detectCrc = true → ProductionWireless.ThenSomeLaw ∧
      m_bus_parser.core.intrinsics.assume true = ok ()) :
    ∃ decoded, ProductionWireless.frameOutcome data detectCrc decoded ∧
      parse detectCrc data = ProductionRootAssembly.wirelessOutcome (ok decoded) assemble := by
  have admitted := linked data detectCrc first convert crcSupport
  cases output : link detectCrc data with
  | vis _ _ => simp [output] at admitted
  | div => simp [output] at admitted
  | ret decoded =>
    refine ⟨decoded, ?_, ?_⟩
    · simpa [output, spec_ok] using admitted
    · rw [forwards_exactly, output]

theorem compatible_from_wire (data : Slice U8)
    (first : m_bus_parser.core.slice.Slice.first data = ok data.val.head?)
    (convert : ProductionWireless.OptionLaw) (law : ProductionWireless.ThenSomeLaw)
    (assumeTrue : m_bus_parser.core.intrinsics.assume true = ok ()) :
    ∃ decoded, ProductionWireless.frameOutcome data true decoded ∧
      ProductionRootAssembly.legacy data = ProductionRootAssembly.wirelessOutcome (ok decoded) assemble :=
  from_wire data true first convert (fun _ => ⟨law, assumeTrue⟩)

theorem crc_free_from_wire (data : Slice U8)
    (first : m_bus_parser.core.slice.Slice.first data = ok data.val.head?)
    (convert : ProductionWireless.OptionLaw) :
    ∃ decoded, ProductionWireless.frameOutcome data false decoded ∧
      ProductionRootAssembly.crcFree data = ProductionRootAssembly.wirelessOutcome (ok decoded) assemble :=
  from_wire data false first convert (by simp)

theorem link_error (data : Slice U8) (detectCrc : Bool) (error : FrameError)
    (first : m_bus_parser.core.slice.Slice.first data = ok data.val.head?)
    (convert : ProductionWireless.OptionLaw)
    (crcSupport : detectCrc = true → ProductionWireless.ThenSomeLaw ∧
      m_bus_parser.core.intrinsics.assume true = ok ())
    (predicted : ProductionWireless.frameOutcome data detectCrc (.Err error)) :
    parse detectCrc data = ok (.Err (.WirelessFrameError error)) := by
  obtain ⟨decoded, agrees, dispatched⟩ := from_wire data detectCrc first convert crcSupport
  rw [ProductionWireless.frameOutcome_unique data detectCrc decoded (.Err error) agrees predicted] at dispatched
  simpa [ProductionRootAssembly.wirelessOutcome] using dispatched

theorem link_error_exact (data : Slice U8) (detectCrc : Bool) (error : FrameError)
    (first : m_bus_parser.core.slice.Slice.first data = ok data.val.head?)
    (convert : ProductionWireless.OptionLaw)
    (crcSupport : detectCrc = true → ProductionWireless.ThenSomeLaw ∧
      m_bus_parser.core.intrinsics.assume true = ok ()) :
    parse detectCrc data = ok (.Err (.WirelessFrameError error)) ↔
      ProductionWireless.frameOutcome data detectCrc (.Err error) := by
  refine ⟨?_, link_error data detectCrc error first convert crcSupport⟩
  intro returned
  obtain ⟨decoded, agrees, dispatched⟩ := from_wire data detectCrc first convert crcSupport
  rw [dispatched] at returned
  cases decoded with
  | Err actual =>
    have same : actual = error := by simpa [ProductionRootAssembly.wirelessOutcome] using returned
    exact same ▸ agrees
  | Ok frame =>
    cases assembled : assemble frame with
    | ret value => simp [ProductionRootAssembly.wirelessOutcome, assembled] at returned
    | div => simp [ProductionRootAssembly.wirelessOutcome, assembled] at returned
    | vis _ _ => simp [ProductionRootAssembly.wirelessOutcome, assembled] at returned

#print axioms compatible_from_wire
#print axioms crc_free_from_wire
#print axioms link_error_exact

end ProductionWirelessRoot
