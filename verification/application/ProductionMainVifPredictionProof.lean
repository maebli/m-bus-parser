import ProductionMainVifProfileProof
import ProductionVifCatalogProof

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer
open m_bus_application_layer.value_information m_bus_application_layer.data_record

namespace ProductionMainVif

def allRows : ProductionVifPrediction.HeadRows :=
  ProductionVifCatalog.rows (expected profileRows)

theorem all_heads : ProductionVifPrediction.HeadExact allRows :=
  ProductionVifCatalog.complete _ profile_catalog

theorem all_head_at (block : ValueInformationBlock) :
    ProductionVifPrediction.HeadAt allRows block :=
  ProductionVifPrediction.head_at allRows all_heads block

theorem processed_all (input : Slice U8) (raw : RawDataRecordHeader)
    (decoded : ProductionRecordHeaderTotal.rawHeader input = ok (.Ok raw)) :
    ProductionProcessedHeader.process raw ⦃ result =>
      ProductionProcessedVifPrediction.observe result = ProductionProcessedVifPrediction.predict allRows raw ⦄ :=
  ProductionProcessedVifPrediction.reached input raw decoded allRows (fun block _ => all_head_at block)

#print axioms processed_all
#print axioms all_heads

end ProductionMainVif
