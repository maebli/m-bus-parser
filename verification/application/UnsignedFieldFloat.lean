import Aeneas

open Aeneas Aeneas.Std Result

namespace m_bus_application_layer
namespace data_information

def proof_unsigned_integer_float (value : U64) : Result Float := ok value.val.toUInt64.toFloat

end data_information
end m_bus_application_layer
