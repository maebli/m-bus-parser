import ProductionAflHeaderProof
import ProductionAuthenticationProof

open Aeneas Aeneas.Std Result m_bus_application_layer m_bus_core
open m_bus_application_layer.m_bus_core.authentication

namespace ProductionAflApplication

theorem compatible_header_error (data : Slice U8) (error : ApplicationLayerError)
    (head : data.val.head? = some 0x90#u8)
    (first : ProductionApplicationEntry.FirstLaw data)
    (marker : ProductionApplicationEntry.AuthMarkerLaw data)
    (rejected : AflHeaderProof.expected data.val = .Err error) :
    parse_application_layer data = ok (.Err error) := by
  rw [ProductionAuthentication.compatible_exact data head first marker]
  simp [ProductionAuthentication.dispatch, AflHeaderProof.parse_error data error rejected]

theorem strict_header_error (data : Slice U8) (error : ApplicationLayerError)
    (head : data.val.head? = some 0x90#u8)
    (first : ProductionApplicationEntry.FirstLaw data)
    (marker : ProductionApplicationEntry.AuthMarkerLaw data)
    (rejected : AflHeaderProof.requireNoMessageLength
        AflHeaderProof.HeaderFields.messageLength (AflHeaderProof.expected data.val) = .Err error) :
    parse_application_layer_strict_afl data = ok (.Err error) := by
  have header := AflHeaderProof.parse_strict_error data error rejected
  rw [ProductionAuthentication.strict_exact data head first marker]
  rw [ProductionAuthentication.exact_policy] at header
  unfold ProductionAuthentication.dispatch
  cases ordinary : AuthenticationHeader.parse data with
  | div => simp [ordinary] at header
  | vis effect continuation => simp [ordinary] at header
  | ret parsed =>
    simp [ordinary] at header ⊢
    simp [header]

#print axioms compatible_header_error
#print axioms strict_header_error

end ProductionAflApplication
