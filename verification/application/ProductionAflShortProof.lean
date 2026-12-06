import ProductionAflNestedProof
import AflShortIteratorProof
import WireBytes

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_core

namespace ProductionAflShort

private def word (low high : U8) : U16 :=
  core.num.U16.from_le_bytes (Array.make 2#usize [low, high])

def expected (outer transport : Slice U8) (ci : U8) : ProductionAuthentication.Application :=
  match transport.val.drop (ProductionShortApplication.headerStart ci).val with
  | access :: status :: low :: high :: payload =>
    ProductionAflFinish.attach outer
      (.VariableDataStructureWithShortTplHeader none none ⟨ci, access, status, ⟨word low high⟩⟩
        (ProductionAflNested.transportSlice payload))
  | _ => .Err .InsufficientData

private def finished (outer : Slice U8) (parsed : ProductionAuthentication.Application) :
    ProductionAuthentication.Application :=
  match parsed with
  | .Err error => .Err error
  | .Ok value => ProductionAflFinish.attach outer value

private theorem exact (outer transport : Slice U8) (strict : Bool) (ci : U8) (tail : List U8)
    (short : ProductionShortApplication.ShortCI ci) (wire : transport.val = ci :: tail) :
    (do let result ← UserDataBlock.parse transport strict; ok (finished outer result)) =
      ok (expected outer transport ci) := by
  have checked := ProductionShortIterator.public_correct transport strict ci tail short wire
  generalize evaluated : UserDataBlock.parse transport strict = result at checked ⊢
  cases result using Result.cases with
  | div => simp at checked
  | vis e k => simp at checked
  | ret parsed =>
    rw [spec_ok] at checked
    simp only [bind_ok]
    rcases body : transport.val.drop (ProductionShortApplication.headerStart ci).val with
      _ | ⟨access, _ | ⟨status, _ | ⟨low, _ | ⟨high, payload⟩⟩⟩⟩
    all_goals simp only [ProductionShortApplication.agrees, expected, body] at *
    all_goals try rw [checked]; rfl
    cases parsed with
    | Err error => contradiction
    | Ok value =>
      cases value <;> try contradiction
      next ell authentication header bytes =>
        cases ell with
        | some ell => contradiction
        | none =>
          cases authentication with
          | some field => contradiction
          | none =>
            obtain ⟨ciField, accessField, statusField, configField, payloadField⟩ := checked
            have packed := WireBytes.littleEndianWord low high
            have width : (word low high).val = low.val + 256 * high.val := by
              simpa only [lift, word, spec_ok] using packed
            have config := UScalar.eq_of_val_eq (configField.trans width.symm)
            have suffix : ProductionAflNested.transportSlice payload = bytes := by
              rw [← payloadField, ProductionAflNested.transport_value]
            obtain ⟨ciByte, accessByte, statusByte, ⟨raw⟩⟩ := header
            simp_all [finished]

theorem public_outcome (data : Slice U8) (strict : Bool)
    (outer : data.val.head? = some 0x90#u8) (fields : AflHeaderProof.HeaderFields)
    (accepted : ProductionAflNested.header data strict = .Ok fields)
    (ci : U8) (tail : List U8) (wire : fields.transport = ci :: tail)
    (short : ProductionShortApplication.ShortCI ci) :
    (if strict then parse_application_layer_strict_afl data else parse_application_layer data) =
      ok (expected data (ProductionAflNested.transportSlice fields.transport) ci) := by
  rw [ProductionAflNested.public_dispatch data strict outer]
  let transport := ProductionAflNested.transportSlice fields.transport
  have transported : transport.val = ci :: tail :=
    (ProductionAflNested.accepted_transport_bytes data strict fields accepted).trans wire
  have head : transport.val.head? = some ci := by simp [transported]
  have ordinary : ci ≠ 0x90#u8 := by
    obtain ⟨byte, first, allowed⟩ :=
      AflHeaderProof.accepted_transport_control data.val fields
        (ProductionAflNested.accepted_header data strict fields accepted)
    rw [wire] at first
    have same : ci = byte := Option.some.inj first
    intro reserved
    subst byte
    subst ci
    exact allowed (by decide)
  have routed := ProductionAflNested.inner_exact transport strict ci head ordinary
  change ProductionAflNested.outcome data strict = ok (expected data transport ci)
  unfold ProductionAflNested.outcome
  rw [accepted]
  simp only
  rw [← routed, ← exact data transport strict ci tail short transported]
  congr 1
  funext result
  cases result <;> rfl

#print axioms public_outcome

end ProductionAflShort
