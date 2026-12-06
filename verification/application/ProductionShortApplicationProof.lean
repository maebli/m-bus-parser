import ProductionShortTransportStatus
import WireBytes
import ProductionApplicationEntryProof

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.m_bus_core

namespace ProductionShortApplication

abbrev SkipBytes := core.iter.adapters.skip.Skip (core.slice.iter.Iter U8)

noncomputable abbrev skipBytes (data : Slice U8) (count : Usize) : Result SkipBytes :=
  core.iter.traits.iterator.Iterator.skip.default
    U8 ⟨data, 0⟩ count

noncomputable abbrev nextByte (iter : SkipBytes) : Result (Option U8 × SkipBytes) :=
  core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator.next
    (core.iter.traits.iterator.IteratorSliceIter U8)
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.nth iter

structure IteratorContract where
  remaining : SkipBytes → List U8 → Prop
  start (data : Slice U8) (count : Usize) : skipBytes data count ⦃ iter => remaining iter (data.val.drop count.val) ⦄
  next (iter : SkipBytes) (tail : List U8) (rep : remaining iter tail) :
    nextByte iter ⦃ fun (byte, after) => byte = tail.head? ∧ remaining after (tail.drop 1) ⦄

abbrev App := core.result.Result UserDataBlock ApplicationLayerError

def agrees (ci : U8) (body : List U8) : App → Prop :=
  match body with
  | access :: status :: low :: high :: payload => fun result =>
    match result with
    | .Ok (.VariableDataStructureWithShortTplHeader none none header bytes) =>
      header.control_information = ci ∧ header.access_number = access ∧
        header.status = status ∧ header.configuration_field.raw.val = low.val + 256 * high.val ∧
        bytes.val = payload
    | _ => False
  | _ => fun result => result = .Err .InsufficientData

private theorem drops (data : Slice U8) (start offset : Usize) (high : U8) (a b c : U8) (payload : List U8)
    (body : data.val.drop start.val = a :: b :: c :: high :: payload)
    (width : offset.val = start.val + 4) :
    offset ≤ data.len ∧ (data.drop offset).val = payload := by
  have length := congrArg List.length body
  have fit : offset.val ≤ data.val.length := by simp at length; omega
  refine ⟨by simpa using fit, ?_⟩
  simp [Slice.drop]
  rw [width, ← List.drop_drop, body]
  rfl

def headerStart (byte : U8) : Usize := if byte = 0xA0#u8 then 2#usize else 1#usize

def payloadStart (byte : U8) : Usize := if byte = 0xA0#u8 then 6#usize else 5#usize

attribute [local simp] core.option.Option.ok_or core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.convert.FromSame.from agrees spec_ok

set_option maxHeartbeats 2000000 in
theorem branch_correct (model : IteratorContract) (data : Slice U8) (ci byte : U8) (tail : List U8)
    (wire : data.val = byte :: tail) :
    UserDataBlock.proof_dispatch_short data ci ⦃ agrees ci (data.val.drop (headerStart byte).val) ⦄ := by
  have width : (payloadStart byte).val = (headerStart byte).val + 4 := by
    unfold payloadStart headerStart
    split <;> simp
  unfold UserDataBlock.proof_dispatch_short
  have head : Slice.index_usize data 0#usize = ok byte := by
    simp [Slice.index_usize, wire]
  have skip : (if byte = 0xA0#u8 then ok 2#usize else ok 1#usize) = ok (headerStart byte) := by
    unfold headerStart
    split <;> simp
  have offset : (if byte = 0xA0#u8 then ok 6#usize else ok 5#usize) = ok (payloadStart byte) := by
    unfold payloadStart
    split <;> simp
  rw [head, bind_ok, skip, bind_ok, offset, bind_ok]
  simp only [core.slice.Slice.iter, bind_ok]
  apply spec_bind (model.start data (headerStart byte))
  intro iter remaining
  rcases body : data.val.drop (headerStart byte).val with _ | ⟨access, _ | ⟨status, _ |
    ⟨low, _ | ⟨high, payload⟩⟩⟩⟩
  all_goals
    rw [body] at remaining
    apply spec_bind (model.next iter _ remaining)
    rintro ⟨first, iter1⟩ ⟨rfl, next1⟩
    simp at next1 ⊢
  all_goals
    apply spec_bind (model.next iter1 _ next1)
    rintro ⟨second, iter2⟩ ⟨rfl, next2⟩
    simp at next2 ⊢
  all_goals
    apply spec_bind (OmsShortTransport.status_preserved status)
    rintro _ rfl
    apply spec_bind (model.next iter2 _ next2)
    rintro ⟨third, iter3⟩ ⟨rfl, next3⟩
    simp at next3 ⊢
  all_goals
    apply spec_bind (model.next iter3 _ next3)
    rintro ⟨fourth, iter4⟩ ⟨rfl, _⟩
    simp
  obtain ⟨fits, exactPayload⟩ := drops data (headerStart byte) (payloadStart byte)
    high access _ low payload body width
  simp [m_bus_core.ConfigurationField.from_bytes]
  apply spec_bind (WireBytes.littleEndianWord low high)
  intro word value
  simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, fits]
  refine ⟨value, ?_⟩
  rw [List.slice, ← List.length_drop, List.take_length]
  simpa [Slice.drop] using exactPayload

def ShortCI (ci : U8) : Prop :=
  ci = 0x5A#u8 ∨ ci = 0x7A#u8 ∨ 0xA0 ≤ ci.val ∧ ci.val ≤ 0xAF

private theorem classify (data : Slice U8) (ci : U8) (supported : ShortCI ci) :
    ProductionApplicationEntry.controlOutcome data ci =
      ok (.Ok (if ci = 0x5A#u8 then .DataSentWithShortTransportLayer else .ApplicationLayerShortTransport)) := by
  rcases supported with rfl | rfl | ⟨low, high⟩
  · rfl
  · rfl
  · obtain ⟨⟨n, fits⟩⟩ := ci
    change 160 ≤ n at low
    change n ≤ 175 at high
    have codes : n = 160 ∨ n = 161 ∨ n = 162 ∨ n = 163 ∨ n = 164 ∨ n = 165 ∨ n = 166 ∨ n = 167 ∨
        n = 168 ∨ n = 169 ∨ n = 170 ∨ n = 171 ∨ n = 172 ∨ n = 173 ∨ n = 174 ∨ n = 175 := by omega
    rcases codes with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem public_correct (model : IteratorContract) (data : Slice U8) (strict : Bool)
    (ci : U8) (tail : List U8) (supported : ShortCI ci)
    (wire : data.val = ci :: tail)
    (first : ProductionApplicationEntry.FirstLaw data)
    (marker : ProductionApplicationEntry.AuthMarkerLaw data) :
    UserDataBlock.parse data strict ⦃ agrees ci (data.val.drop (headerStart ci).val) ⦄ := by
  have ordinary : ci ≠ 0x90#u8 := by
    rcases supported with rfl | rfl | ⟨low, _⟩
    · decide
    · decide
    · intro bad
      subst ci
      simp at low
  rw [ProductionApplicationEntry.parser_exact data strict first marker]
  simp only [ProductionApplicationEntry.outcome, wire, List.head?_cons, ite_eq_right ordinary,
    classify data ci supported, bind_ok]
  by_cases master : ci = 0x5A#u8
  · simp only [ite_eq_left master, ProductionApplicationEntry.route, ← wire]
    exact branch_correct model data ci ci tail wire
  · simp only [ite_eq_right master, ProductionApplicationEntry.route, ← wire]
    exact branch_correct model data ci ci tail wire

theorem compatible_correct (model : IteratorContract) (data : Slice U8) (ci : U8) (tail : List U8)
    (supported : ShortCI ci) (wire : data.val = ci :: tail)
    (first : ProductionApplicationEntry.FirstLaw data)
    (marker : ProductionApplicationEntry.AuthMarkerLaw data) :
    parse_application_layer data ⦃ agrees ci (data.val.drop (headerStart ci).val) ⦄ :=
  public_correct model data false ci tail supported wire first marker

theorem strict_correct (model : IteratorContract) (data : Slice U8) (ci : U8) (tail : List U8)
    (supported : ShortCI ci) (wire : data.val = ci :: tail)
    (first : ProductionApplicationEntry.FirstLaw data)
    (marker : ProductionApplicationEntry.AuthMarkerLaw data) :
    parse_application_layer_strict_afl data ⦃ agrees ci (data.val.drop (headerStart ci).val) ⦄ :=
  public_correct model data true ci tail supported wire first marker

#print axioms compatible_correct
#print axioms strict_correct
#print axioms branch_correct
#print axioms public_correct

end ProductionShortApplication
