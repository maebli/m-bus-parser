import ProductionWiredAllReturnProof
import ProductionWiredStrictCompatibilityProof

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data wired_mbus_link_layer m_bus_application_layer m_bus_core
open ProductionWiredRoot

namespace ProductionWiredOutcome

abbrev LinkResult := core.result.Result WiredFrame FrameError

theorem prediction_unique (prediction : ProductionWired.Prediction) (a b : LinkResult)
    (left : prediction.agrees a) (right : prediction.agrees b) : a = b := by
  cases prediction with
  | exact result =>
    exact left.trans right.symm
  | payload control function address bytes =>
    cases a with
    | Err error => contradiction
    | Ok first =>
      cases b with
      | Err error => contradiction
      | Ok second =>
        cases first <;> cases second <;> simp_all [ProductionWired.Prediction.agrees,
          ProductionWired.carries, Slice.eq_iff]

private theorem link_spec (wire : Slice U8) :
    ∃ linked, link wire = ok linked ∧ (ProductionWired.predict wire.val).agrees linked := by
  have checked := ProductionWired.parse_correct ProductionWiredStd.slice_fold wire rfl rfl
  change link wire ⦃ (ProductionWired.predict wire.val).agrees ⦄ at checked
  cases ran : link wire with
  | div => simp [ran] at checked
  | vis error resume => simp [ran] at checked
  | ret linked => exact ⟨linked, rfl, (spec_ok _).mp (ran ▸ checked)⟩

def LinkRejects (wire : Slice U8) (error : MbusError) : Prop :=
  ∃ reason : FrameError, error = .FrameError reason ∧
    (ProductionWired.predict wire.val).agrees (.Err reason)

def ApplicationRejects (wire : Slice U8) (error : MbusError) : Prop :=
  ∃ (frame : WiredFrame) (body : Slice U8) (reason : ApplicationLayerError),
    (ProductionWired.predict wire.val).agrees (.Ok frame) ∧
    payload frame = some body ∧ parse_application_layer_strict_afl body = ok (.Err reason) ∧
    error = .ApplicationLayerError reason

theorem compatible_rejects_iff (wire : Slice U8) (error : MbusError) :
    legacy wire = ok (.Err error) ↔ LinkRejects wire error := by
  obtain ⟨linked, decoded, valid⟩ := link_spec wire
  constructor
  · intro failed
    rw [ProductionWiredRoot.legacy_exact, ProductionWiredRoot.outcome, decoded] at failed
    cases linked with
    | Err reason =>
      have same : MbusError.FrameError reason = error := by simpa using failed
      exact ⟨reason, same.symm, valid⟩
    | Ok frame =>
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at failed
      cases assembled : assemble frame (parserFor false) <;> simp [assembled] at failed
  · rintro ⟨reason, rfl, agrees⟩
    have exactLink := prediction_unique _ _ _ valid agrees
    simp [ProductionWiredRoot.legacy_exact, ProductionWiredRoot.outcome, decoded, exactLink]

theorem strict_rejects_iff (wire : Slice U8) (error : MbusError) :
    strict wire = ok (.Err error) ↔ LinkRejects wire error ∨ ApplicationRejects wire error := by
  obtain ⟨linked, decoded, valid⟩ := link_spec wire
  constructor
  · intro failed
    rw [ProductionWiredRoot.strict_exact, ProductionWiredRoot.outcome, decoded] at failed
    cases linked with
    | Err reason =>
      have same : MbusError.FrameError reason = error := by simpa using failed
      exact Or.inl ⟨reason, same.symm, valid⟩
    | Ok frame =>
      simp only [Std.bind_ok, ↓reduceIte] at failed
      unfold assemble at failed
      rcases bytes : payload frame with _ | body
      · simp [bytes, require] at failed
      · simp only [bytes, parserFor, ↓reduceIte, Std.bind_assoc] at failed
        cases returned : parse_application_layer_strict_afl body with
        | div => simp [returned] at failed
        | vis error resume => simp [returned] at failed
        | ret application =>
          cases application with
          | Ok block => simp [returned, require] at failed
          | Err reason =>
            have same : MbusError.ApplicationLayerError reason = error := by
              simpa [returned, require] using failed
            exact Or.inr ⟨frame, body, reason, valid, bytes, returned, same.symm⟩
  · rintro (⟨reason, rfl, agrees⟩ | ⟨frame, body, reason, agrees, hasBody, failed, rfl⟩)
    · have exactLink := prediction_unique _ _ _ valid agrees
      simp [ProductionWiredRoot.strict_exact, ProductionWiredRoot.outcome, decoded, exactLink]
    · have exactLink := prediction_unique _ _ _ valid agrees
      exact strict_rejects_failed_application wire frame body reason (decoded.trans (congrArg ok exactLink)) hasBody failed

theorem compatible_accepts_iff (wire : Slice U8) :
    (∃ packet, legacy wire = ok (.Ok packet)) ↔
      ∃ frame, (ProductionWired.predict wire.val).agrees (.Ok frame) := by
  obtain ⟨linked, decoded, valid⟩ := link_spec wire
  obtain ⟨result, ran⟩ := ProductionWiredAllReturn.public_wired wire false
  change legacy wire = ok result at ran
  cases linked with
  | Err reason =>
    have equality := (compatible_rejects_iff wire (.FrameError reason)).2 ⟨reason, rfl, valid⟩
    constructor
    · rintro ⟨packet, accepted⟩
      simp [equality] at accepted
    · rintro ⟨frame, accepted⟩
      have := prediction_unique _ _ _ valid accepted
      contradiction
  | Ok frame =>
    constructor
    · intro _
      exact ⟨frame, valid⟩
    · intro _
      cases result with
      | Ok packet => exact ⟨packet, ran⟩
      | Err error =>
        obtain ⟨reason, _, rejected⟩ := (compatible_rejects_iff wire error).1 ran
        have := prediction_unique _ _ _ valid rejected
        contradiction

private theorem accepts_after_conversion (wire : Slice U8) (packet : Packet)
    (converted : strict wire = (do
      let compatible ← legacy wire
      ok (ProductionWiredStrictCompatibility.strictResult compatible))) :
    strict wire = ok (.Ok packet) ↔ legacy wire = ok (.Ok packet) ∧ packet.application_error = none := by
  rw [converted]
  cases ran : legacy wire with
  | div => simp
  | vis error resume => simp
  | ret result =>
    cases result with
    | Err error => simp [ProductionWiredStrictCompatibility.strictResult]
    | Ok actual =>
      cases stored : actual.application_error <;>
        simp_all [ProductionWiredStrictCompatibility.strictResult, require] <;>
        intro same <;> subst packet <;> simp_all

private theorem stored_error_after_conversion (wire : Slice U8) (error : ApplicationLayerError)
    (converted : strict wire = (do
      let compatible ← legacy wire
      ok (ProductionWiredStrictCompatibility.strictResult compatible))) :
    strict wire = ok (.Err (.ApplicationLayerError error)) ↔
      ∃ packet, legacy wire = ok (.Ok packet) ∧ packet.application_error = some error := by
  rw [converted]
  cases ran : legacy wire with
  | div => simp
  | vis event resume => simp
  | ret result =>
    cases result with
    | Err denied =>
      have ⟨reason, shape, _⟩ := (compatible_rejects_iff wire denied).1 ran
      simp [shape, ProductionWiredStrictCompatibility.strictResult]
    | Ok packet =>
      cases stored : packet.application_error <;>
        simp_all [ProductionWiredStrictCompatibility.strictResult, require]

theorem agreeing_accepts (wire : Slice U8) (packet : Packet)
    (agrees : ∀ frame body, link wire = ok (.Ok frame) → payload frame = some body →
      parse_application_layer_strict_afl body = parse_application_layer body) :
    strict wire = ok (.Ok packet) ↔ legacy wire = ok (.Ok packet) ∧ packet.application_error = none :=
  accepts_after_conversion wire packet (ProductionWiredStrictCompatibility.at_link_agreement wire agrees)

theorem agreeing_stored_error (wire : Slice U8) (error : ApplicationLayerError)
    (agrees : ∀ frame body, link wire = ok (.Ok frame) → payload frame = some body →
      parse_application_layer_strict_afl body = parse_application_layer body) :
    strict wire = ok (.Err (.ApplicationLayerError error)) ↔
      ∃ packet, legacy wire = ok (.Ok packet) ∧ packet.application_error = some error :=
  stored_error_after_conversion wire error (ProductionWiredStrictCompatibility.at_link_agreement wire agrees)

theorem ordinary_accepts (wire : Slice U8) (packet : Packet)
    (ordinary : ProductionWiredStrictCompatibility.directLink (ProductionWired.predict wire.val) = true) :
    strict wire = ok (.Ok packet) ↔ legacy wire = ok (.Ok packet) ∧ packet.application_error = none :=
  accepts_after_conversion wire packet (ProductionWiredStrictCompatibility.from_wire wire ordinary)

theorem ordinary_stored_error (wire : Slice U8) (error : ApplicationLayerError)
    (ordinary : ProductionWiredStrictCompatibility.directLink (ProductionWired.predict wire.val) = true) :
    strict wire = ok (.Err (.ApplicationLayerError error)) ↔
      ∃ packet, legacy wire = ok (.Ok packet) ∧ packet.application_error = some error :=
  stored_error_after_conversion wire error (ProductionWiredStrictCompatibility.from_wire wire ordinary)

#print axioms compatible_rejects_iff
#print axioms strict_rejects_iff
#print axioms compatible_accepts_iff
#print axioms agreeing_accepts
#print axioms agreeing_stored_error
#print axioms ordinary_accepts
#print axioms ordinary_stored_error

end ProductionWiredOutcome
