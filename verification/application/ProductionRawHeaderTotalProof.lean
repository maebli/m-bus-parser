import RawParseOnFormatMessage
import DifeLengthOnFormatMessage
import HeaderStdOnFormatMessage

open Aeneas Aeneas.Std Result WP m_bus_application_layer

namespace ProductionRawHeaderTotal

noncomputable abbrev rawHeader := ProductionHeaderExtension.headerParse

theorem raw_header_returns (ascii : ProductionVifWire.AsciiLaw) (input : Slice U8) :
    ∃ outcome, rawHeader input = ok outcome := by
  apply ProductionHeaderExtension.raw_parse_returns _ ProductionHeaderStd.dife_count_exact
    ProductionDifeLength.dife_len_exact _ input
  · intro bytes
    rw [ProductionHeaderStd.split_exact]
    cases wire : bytes.val <;> simp [spec_ok, wire, ProductionDib.splitAgrees]
  · intro bytes
    exact ProductionVifWire.raw_vif_returns (fun _ => rfl) ProductionHeaderStd.vif_scan_exact
      ascii ProductionHeaderStd.vife_len_exact bytes

#print axioms raw_header_returns

end ProductionRawHeaderTotal
