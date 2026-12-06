import ProductionMainVifCatalogProof
import ProductionLegacySensorRowsProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer.value_information
open ProductionSensorTable

namespace ProductionMainVif

abbrev profileRows : SensorRows := legacyRow

theorem profile_nested : NestedExact profileRows := legacy_nested

theorem profile_catalog (first second : Option U8) :
    proof_main_head first second = ok (expected profileRows first second) :=
  first_second profileRows profile_nested first second

#print axioms profile_catalog

end ProductionMainVif
