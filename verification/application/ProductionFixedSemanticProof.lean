import ProductionFixedCounterProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.m_bus_core
namespace ProductionFixedResponse

abbrev Fault := Array U8 4#usize × Nat

def decimal (digits : Array U8 4#usize) : Except Fault Nat :=
  (MeterIdentification.decimalValue 0 digits.val.reverse).mapError (fun partialValue => (digits, partialValue))

def countValue (digits : Array U8 4#usize) (status : U8) : Except Fault Int :=
  if status &&& 1#u8 = 1#u8 then .ok (core.num.I32.from_le_bytes digits).val
  else (decimal digits).map Int.ofNat

def represents (value : α → β → Prop) (expected : Except Fault α)
    (actual : core.result.Result β ApplicationLayerError) : Prop :=
  match expected, actual with
  | .ok number, .Ok decoded => value number decoded
  | .error (digits, partialValue), .Err (.IdentificationNumberError reported acc) =>
    reported = digits ∧ acc.val = partialValue
  | _, _ => False

private theorem evaluated {α : Type} {computation : Result α} {post : α → Prop}
    (returns : computation ⦃ post ⦄) : ∃ x, computation = ok x ∧ post x := by
  cases h : computation <;> simp_all

private theorem identifier_result (digits : Array U8 4#usize) :
    IdentificationNumber.from_bcd_hex_digits digits
      ⦃ represents (fun number id => id.number.val = number) (decimal digits) ⦄ := by
  obtain ⟨value, returns, agrees⟩ := evaluated (MeterIdentification.identification_correct digits)
  simp [IdentificationNumber.from_bcd_hex_digits, returns]
  cases value with
  | Ok number =>
    simp only [MeterIdentification.hasValue] at agrees
    simp [core.result.Result.Insts.CoreOpsTry.branch, represents, decimal, Except.mapError, agrees, spec_ok]
  | Err error =>
    cases error <;> simp [MeterIdentification.hasValue] at agrees
    rename_i reported acc
    obtain ⟨rfl, exactValue⟩ := agrees
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, represents, decimal, Except.mapError, exactValue, spec_ok]

private theorem counter_result (ci status a b c d : U8) :
    counter (ci,status) (group a b c d)
      ⦃ represents (fun number decoded => decoded.count.val = number) (countValue (ordered ci a b c d) status) ⦄ := by
  let digits := ordered ci a b c d
  obtain ⟨outcome, returns, agrees⟩ := evaluated (counter_value ci status a b c d)
  rw [returns, spec_ok]
  change represents _ (countValue digits status) outcome
  change counterResult digits status outcome at agrees
  by_cases binary : status &&& 1#u8 = 1#u8
  · simp [binary, counterResult] at agrees
    obtain ⟨value, rfl, field⟩ := agrees
    simp [countValue, binary, represents, field]
  · cases value : MeterIdentification.decimalValue 0 digits.val.reverse with
    | ok n =>
      simp [counterResult, binary, value] at agrees
      obtain ⟨out, rfl, field⟩ := agrees
      simp [countValue, binary, decimal, Except.mapError, Except.map, value, represents, field]
    | error partialValue =>
      simp [counterResult, binary, value] at agrees
      obtain ⟨out, rfl, field⟩ := agrees
      simp [countValue, binary, decimal, Except.mapError, Except.map, value, represents, field]


private def thenParse (step : Result (core.result.Result α ApplicationLayerError))
    (next : α → Result (core.result.Result β ApplicationLayerError)) : Result (core.result.Result β ApplicationLayerError) := do
  let output ← step
  match output with
  | .Ok item => next item
  | .Err error => ok (.Err error)

private theorem sequence {α β γ δ : Type} (pre : α → β → Prop) (post : γ → δ → Prop)
    (expected : Except Fault α) (first : Result (core.result.Result β ApplicationLayerError))
    (next : α → Except Fault γ) (step : β → Result (core.result.Result δ ApplicationLayerError))
    (firstAgrees : first ⦃ represents pre expected ⦄)
    (nextAgrees : ∀ a b, pre a b → step b ⦃ represents post (next a) ⦄) :
    thenParse first step ⦃ represents post (expected.bind next) ⦄ := by
  obtain ⟨value, returns, agrees⟩ := evaluated firstAgrees
  rw [thenParse, returns, bind_ok]
  cases expected with
  | ok x =>
    cases value with
    | Err e => simp [represents] at agrees
    | Ok y => exact nextAgrees x y agrees
  | error fault =>
    obtain ⟨digits, partialValue⟩ := fault
    cases value with
    | Ok y => simp [represents] at agrees
    | Err error =>
      cases error <;> simp [represents] at agrees
      simp [represents, Except.bind, spec_ok, agrees]

theorem exact_fields (data : Slice U8) (strict : Bool) (ci a b c d access status u0 u1 i j k l m n o p : U8)
    (supported : Supported ci) (wire : data.val = [ci,a,b,c,d,access,status,u0,u1,i,j,k,l,m,n,o,p]) :
    UserDataBlock.parse data strict ⦃ represents
      (fun (values : Nat × Int × Int) block => ∃ id first second,
        block = .FixedDataStructure id access status (core.num.U16.from_be_bytes (Array.make 2#usize [u0,u1])) first second ∧
          id.number.val = values.1 ∧ first.count.val = values.2.1 ∧ second.count.val = values.2.2)
      (do let id ← decimal (ordered ci a b c d)
          let first ← countValue (ordered ci i j k l) status
          let second ← countValue (ordered ci m n o p) status
          pure (id, first, second)) ⦄ := by
  rw [exact_width data strict ci a b c d access status u0 u1 i j k l m n o p supported wire]
  let finish (id : IdentificationNumber) (first second : Counter) : Result ProductionApplicationEntry.Output :=
    ok (.Ok (.FixedDataStructure id access status (core.num.U16.from_be_bytes (Array.make 2#usize [u0,u1])) first second))
  let outcome (v : Nat × Int × Int) (block : UserDataBlock) := ∃ id first second,
    block = .FixedDataStructure id access status (core.num.U16.from_be_bytes (Array.make 2#usize [u0,u1])) first second ∧
      id.number.val = v.1 ∧ first.count.val = v.2.1 ∧ second.count.val = v.2.2
  let lastValue := countValue (ordered ci m n o p) status
  let firstValue := countValue (ordered ci i j k l) status
  let lastCount := counter (ci,status) (group m n o p)
  let firstCount := counter (ci,status) (group i j k l)
  have project : resultFor ci (group a b c d) (group i j k l) (group m n o p) access status u0 u1 =
      thenParse (IdentificationNumber.from_bcd_hex_digits (ordered ci a b c d))
        (fun id => thenParse firstCount (fun first => thenParse lastCount (finish id first))) := by
    unfold resultFor thenParse
    rw [wire_order, bind_ok]
    congr 1
    funext id
    cases id <;> simp [firstCount, lastCount, finish]
    congr 1
    funext first
    cases first <;> simp
    congr 1
    funext second
    cases second <;> rfl
  rw [project]
  change thenParse (IdentificationNumber.from_bcd_hex_digits (ordered ci a b c d))
      (fun id => thenParse firstCount (fun first => thenParse lastCount (finish id first)))
    ⦃ represents outcome ((decimal (ordered ci a b c d)).bind
      (fun id => firstValue.bind (fun x => lastValue.bind (fun y => .ok (id,x,y))))) ⦄
  apply sequence _ outcome _ _ (fun id => firstValue.bind (fun x => lastValue.bind (fun y => .ok (id,x,y))))
    (fun id => thenParse firstCount (fun first => thenParse lastCount (finish id first))) (identifier_result (ordered ci a b c d))
  intro idValue id idExact
  apply sequence _ outcome _ _ (fun x => lastValue.bind (fun y => .ok (idValue,x,y)))
    (fun first => thenParse lastCount (finish id first)) (counter_result ci status i j k l)
  intro firstNum first firstExact
  apply sequence _ outcome _ _ (fun y => .ok (idValue,firstNum,y)) (finish id first)
    (counter_result ci status m n o p)
  intro secondNum second secondExact
  simp [finish, represents, outcome, spec_ok, idExact, firstExact, secondExact]

#print axioms exact_fields
end ProductionFixedResponse
