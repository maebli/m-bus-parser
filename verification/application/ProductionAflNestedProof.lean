import ProductionAflFinishProof
import ProductionAflHeaderProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_core authentication

namespace ProductionAflNested

abbrev WireFields := core.result.Result AflHeaderProof.HeaderFields ApplicationLayerError

def header (data : Slice U8) (strict : Bool) : WireFields :=
  let parsed := AflHeaderProof.expected data.val
  if strict then AflHeaderProof.requireNoMessageLength AflHeaderProof.HeaderFields.messageLength parsed
  else parsed

def transportSlice (bytes : List U8) : Slice U8 :=
  Slice.from (bytes.take Usize.max) (by simp)

theorem transport_value (actual : Slice U8) : transportSlice actual.val = actual := by
  apply Slice.ext
  simp [transportSlice, List.take_of_length_le actual.property]

noncomputable def inner (data : Slice U8) (strict : Bool) : Result ProductionApplicationEntry.Output := do
  match data.val.head? with
  | none => ok (.Err .MissingControlInformation)
  | some byte =>
    let selected ← ProductionApplicationEntry.controlOutcome data byte
    match selected with
    | .Err error => ok (.Err error)
    | .Ok control => ProductionApplicationEntry.route data strict byte control

theorem inner_exact (data : Slice U8) (strict : Bool) (byte : U8)
    (head : data.val.head? = some byte) (ordinary : byte ≠ 0x90#u8) :
    UserDataBlock.parse data strict = inner data strict := by
  rw [ProductionPublicDispatch.exact]
  simp [ProductionApplicationEntry.outcome, inner, head, ordinary]
  congr 1
  funext selected
  cases selected <;> rfl

noncomputable def outcome (data : Slice U8) (strict : Bool) : Result ProductionAuthentication.Application := do
  match header data strict with
  | .Err error => ok (.Err error)
  | .Ok fields =>
    let result ← inner (transportSlice fields.transport) strict
    match result with
    | .Err error => ok (.Err error)
    | .Ok block => ok (ProductionAflFinish.attach data block)

theorem accepted_header (data : Slice U8) (strict : Bool) (fields : AflHeaderProof.HeaderFields)
    (accepted : header data strict = .Ok fields) :
    AflHeaderProof.expected data.val = .Ok fields := by
  unfold header at accepted
  cases strict
  · exact accepted
  · simp only [↓reduceIte, AflHeaderProof.requireNoMessageLength] at accepted
    split at accepted
    · contradiction
    · split at accepted
      · cases accepted
        assumption
      · contradiction

theorem accepted_transport_bytes (data : Slice U8) (strict : Bool) (fields : AflHeaderProof.HeaderFields)
    (accepted : header data strict = .Ok fields) :
    (transportSlice fields.transport).val = fields.transport := by
  have proper := AflHeaderProof.transport_shorter data.val fields (accepted_header data strict fields accepted)
  have fits := Nat.le_trans (Nat.le_of_lt proper) data.property
  simp [transportSlice, List.take_of_length_le fits]

private theorem accepted_ordinary (data : Slice U8) (strict : Bool) (fields : AflHeaderProof.HeaderFields)
    (accepted : header data strict = .Ok fields) :
    ∃ byte, fields.transport.head? = some byte ∧ byte ≠ 0x90#u8 := by
  have ordinary := accepted_header data strict fields accepted
  obtain ⟨byte, head, permitted⟩ := AflHeaderProof.accepted_transport_control _ _ ordinary
  refine ⟨byte, head, ?_⟩
  intro same
  subst byte
  exact permitted (by decide)

private theorem run_exact (data : Slice U8) (strict : Bool) :
    UserDataBlock.parse_authenticated data strict = outcome data strict := by
  rw [ProductionAflFinish.dispatch_exact]
  have headerRun : (if strict then AuthenticationHeader.parse_strict data else AuthenticationHeader.parse data)
      ⦃ parsed => AflHeaderProof.fields parsed = header data strict ⦄ := by
    cases strict
    · exact AflHeaderProof.parse_correct data
    · exact AflHeaderProof.parse_strict_correct data
  have dispatchWith : ProductionAflFinish.dispatch data strict = (do
      let parsed ← if strict then AuthenticationHeader.parse_strict data else AuthenticationHeader.parse data
      match parsed with
      | .Err error => ok (.Err error)
      | .Ok fields =>
        let nested ← UserDataBlock.parse fields.transport strict
        match nested with
        | .Err error => ok (.Err error)
        | .Ok block => ok (ProductionAflFinish.attach data block)) := by
    unfold ProductionAflFinish.dispatch
    cases strict
    · rfl
    · simp only [↓reduceIte, ProductionAuthentication.exact_policy]
      rw [Std.bind_assoc]
      congr 1
      funext parsed
      simp
      rfl
  rw [dispatchWith]
  generalize run : (if strict then AuthenticationHeader.parse_strict data else AuthenticationHeader.parse data) = result at headerRun ⊢
  cases result using Result.cases with
  | div => simp at headerRun
  | vis e k => simp at headerRun
  | ret parsed =>
    have agrees := (spec_ok parsed).mp headerRun
    cases parsed with
    | Err error => simp [outcome, ← agrees, AflHeaderProof.fields]
    | Ok fields =>
      have model : header data strict = .Ok ⟨fields.message_control, fields.key_information, fields.message_counter,
            fields.message_length, fields.mac.val, fields.transport.val⟩ := agrees.symm
      obtain ⟨byte, head, ordinary⟩ := accepted_ordinary data strict _ model
      simp [outcome, model, transport_value, inner_exact fields.transport strict byte head ordinary]
      rfl

theorem public_dispatch (data : Slice U8) (strict : Bool)
    (head : data.val.head? = some 0x90#u8) :
    (if strict then parse_application_layer_strict_afl data else parse_application_layer data) =
      outcome data strict := by
  rw [ProductionAflFinish.public_dispatch data strict head]
  exact (ProductionAflFinish.dispatch_exact data strict).symm.trans (run_exact data strict)

theorem rejected_nested_ci (data : Slice U8) (strict : Bool)
    (outer : data.val.head? = some 0x90#u8) (fields : AflHeaderProof.HeaderFields)
    (accepted : header data strict = .Ok fields) (ci : U8)
    (head : fields.transport.head? = some ci)
    (rejected : ProductionApplicationEntry.controlOutcome (transportSlice fields.transport) ci =
      ok (.Err (.InvalidControlInformation ci))) :
    (if strict then parse_application_layer_strict_afl data else parse_application_layer data) =
      ok (.Err (.InvalidControlInformation ci)) := by
  rw [public_dispatch data strict outer]
  simp [outcome, accepted, inner, accepted_transport_bytes data strict fields accepted, head, rejected]

theorem nested_without_transport (data : Slice U8) (strict : Bool)
    (outer : data.val.head? = some 0x90#u8) (fields : AflHeaderProof.HeaderFields)
    (accepted : header data strict = .Ok fields)
    (head : fields.transport.head? = some 0x78#u8) :
    (if strict then parse_application_layer_strict_afl data else parse_application_layer data) =
      ok (.Err ProductionAflFinish.Failure) := by
  rw [public_dispatch data strict outer]
  have classified : ProductionApplicationEntry.controlOutcome (transportSlice fields.transport) 0x78#u8 =
    ok (.Ok .ApplicationLayerNoTransport) := rfl
  simp [outcome, accepted, inner, accepted_transport_bytes data strict fields accepted, head,
    classified, ProductionApplicationEntry.route, ProductionAflFinish.attach]

#print axioms rejected_nested_ci
#print axioms nested_without_transport
#print axioms public_dispatch

theorem reparse_authentication (data : Slice U8) (strict : Bool) (fields : AflHeaderProof.HeaderFields)
    (accepted : header data strict = .Ok fields) :
    ∃ auth, authentication.AuthenticationHeader.parse data = ok (.Ok auth) ∧
      AflHeaderProof.fields (.Ok auth) = .Ok fields := by
  have checked := AflHeaderProof.parse_correct data
  rw [accepted_header data strict fields accepted] at checked
  cases ran : authentication.AuthenticationHeader.parse data with
  | div => simp [ran] at checked
  | vis event resume => simp [ran] at checked
  | ret decoded =>
    rw [ran, spec_ok] at checked
    cases decoded with
    | Err error => simp [AflHeaderProof.fields] at checked
    | Ok auth => exact ⟨auth, rfl, checked⟩

#print axioms reparse_authentication

end ProductionAflNested
