import BlockCrcProof

open Aeneas Aeneas.Std Result WP wireless_mbus_link_layer

namespace OmsFormatA

def payloadValid (wire : List U8) (left : Nat) : Bool :=
  if left = 0 then decide (wire.length = 0) else
    let count := min left 16
    let size := count + 2
    decide (size ≤ wire.length) && blockValid (wire.take size) &&
      payloadValid (wire.drop size) (left - count)
termination_by left
decreasing_by simp_wf; omega

private theorem payload_correct (data : Slice U8) (start left : Usize)
    (inside : start.val ≤ data.val.length) (budget : start.val + 3 * left.val ≤ 1024) :
    FormatAFrame.new_strict_loop data start left ⦃ (offset : Usize) (rest : Usize) =>
      decide (rest.val = 0 ∧ offset.val = data.val.length) = payloadValid (data.val.drop start.val) left.val ⦄ := by
  unfold FormatAFrame.new_strict_loop
  apply loop.spec_decr_nat
    (fun (_, rest) => rest.val)
    (fun (offset, rest) => offset.val ≤ data.val.length ∧ offset.val + 3 * rest.val ≤ 1024 ∧
      payloadValid (data.val.drop offset.val) rest.val = payloadValid (data.val.drop start.val) left.val)
  · rintro ⟨offset, rest⟩ ⟨within, bounded, invariant⟩
    dsimp only at within bounded invariant ⊢
    unfold FormatAFrame.new_strict_loop.body
    by_cases empty : rest.val = 0
    · have done : ¬0#usize < rest := by scalar_tac
      simp [done, spec_ok, empty] at ⊢
      rw [← invariant, payloadValid.eq_1]
      simp only [empty, ↓reduceIte, List.length_drop, decide_eq_decide]
      omega
    · have positive : 0#usize < rest := by scalar_tac
      simp [positive, lift]
      step
      step
      have count : (core.cmp.impls.OrdUsize.min rest 16#usize).val = min rest.val 16 := by
        by_cases small : rest.val ≤ 16
        · simp [core.cmp.impls.OrdUsize.min, small, Nat.not_lt_of_ge small]
        · simp [core.cmp.impls.OrdUsize.min, min_def, small, Nat.lt_of_not_ge small]
      have ending : «end».val = offset.val + min rest.val 16 + 2 := by omega
      rw [payloadValid.eq_1] at invariant
      simp only [empty, ↓reduceIte] at invariant
      by_cases truncated : data.val.length < «end».val
      · have short : ¬min rest.val 16 + 2 ≤ (data.val.drop offset.val).length := by simp; omega
        simp only [short, decide_false, Bool.false_and] at invariant
        simpa [truncated, spec_ok, empty] using invariant
      · simp [truncated]
        step
        step
        have fits : min rest.val 16 + 2 ≤ (data.val.drop offset.val).length := by simp; omega
        have block : s.val = (data.val.drop offset.val).take (min rest.val 16 + 2) := by
          simp [s_post, List.slice, ending, Nat.add_assoc]
        rw [← block, ← b_post] at invariant
        cases b with
        | false => simpa [spec_ok, empty] using invariant
        | true =>
          simp only [↓reduceIte]
          step
          simp only [fits, decide_true, Bool.true_and, List.drop_drop] at invariant
          refine ⟨by omega, by omega, ?_, by omega⟩
          simpa only [payload_left1_post, count, ending, Nat.add_assoc] using invariant
  · exact ⟨inside, budget, rfl⟩

def wireValid (wire : List U8) : Bool :=
  let length := wire[0]!.val + 1
  decide (12 ≤ wire.length) && decide (11 ≤ length) && blockValid (wire.take 12) &&
    payloadValid (wire.drop 12) (length - 10)

def agrees (input : Slice U8) : Option FormatAFrame → Prop
  | none => wireValid input.val = false
  | some frame => wireValid input.val = true ∧ frame.data = input ∧ frame.length.val = input.val[0]!.val + 1

theorem strict_correct (data : Slice U8) : FormatAFrame.new_strict data ⦃ agrees data ⦄ := by
  unfold FormatAFrame.new_strict
  dsimp only
  split
  · simp [spec_ok, agrees, wireValid, show ¬12 ≤ data.val.length by scalar_tac]
  · have headerSize : 12 ≤ data.val.length := by scalar_tac
    step
    simp [lift]
    step
    have lengthByte : data.val[0]!.val + 1 = length.val := by
      rw [getElem!_pos data.val 0 (by omega), ← i1_post]
      simpa using length_post.symm
    by_cases short : length.val < 11
    · simp only [short, ↓reduceIte, spec_ok, agrees, wireValid, lengthByte, Nat.not_le_of_lt short,
        decide_false, Bool.and_false, Bool.false_and]
    · simp [short]
      step
      step
      have header : blockValid (data.val.take 12) = b := by simpa [s_post, List.slice] using b_post.symm
      cases b with
      | false => simp [spec_ok, agrees, wireValid, header]
      | true =>
        simp only [↓reduceIte]
        step
        have byteBound : i1.val < 256 := by scalar_tac
        apply spec_bind (payload_correct data 12#usize payload_left (by simpa using headerSize) (by scalar_tac))
        rintro ⟨offset, rest⟩ agreement
        change decide (rest.val = 0 ∧ offset.val = data.val.length) =
          payloadValid (data.val.drop 12) payload_left.val at agreement
        have frameValid : wireValid data.val = decide (rest.val = 0 ∧ offset.val = data.val.length) := by
          unfold wireValid
          dsimp only
          rw [lengthByte, ← payload_left_post, ← agreement]
          simp [headerSize, Nat.le_of_not_gt short, header]
        change (if rest = 0#usize then
          if offset = data.len then ok (some ⟨data, length⟩) else ok none
          else ok none) ⦃ agrees data ⦄
        have exhausted : rest = 0#usize ↔ rest.val = 0 := UScalar.eq_equiv _ _
        have consumed : offset = data.len ↔ offset.val = data.val.length := UScalar.eq_equiv _ _
        by_cases finished : rest.val = 0 <;> by_cases exactLength : offset.val = data.val.length <;>
          simp only [exhausted, consumed, finished, exactLength, ↓reduceIte, spec_ok, agrees,
            frameValid, lengthByte] <;> simp

theorem strict_agrees_unique (data : Slice U8) (left right : Option FormatAFrame)
    (leftAgrees : agrees data left) (rightAgrees : agrees data right) : left = right := by
  cases left <;> cases right <;> simp only [agrees] at leftAgrees rightAgrees
  case none.none => rfl
  case none.some => simp_all
  case some.none => simp_all
  case some.some left right =>
    have sameData := leftAgrees.2.1.trans rightAgrees.2.1.symm
    have sameLength := UScalar.eq_of_val_eq (leftAgrees.2.2.trans rightAgrees.2.2.symm)
    cases left
    cases right
    simp_all

theorem strict_exact (data : Slice U8) (outcome : Option FormatAFrame) :
    FormatAFrame.new_strict data = ok outcome ↔ agrees data outcome := by
  constructor
  · intro returned
    have checked := strict_correct data
    rw [returned, spec_ok] at checked
    exact checked
  · intro expected
    have checked := strict_correct data
    cases returned : FormatAFrame.new_strict data with
    | ret actual =>
      rw [returned, spec_ok] at checked
      exact congrArg ok (strict_agrees_unique data actual outcome checked expected)
    | vis effect continuation => simp [returned] at checked
    | div => simp [returned] at checked

#print axioms strict_exact

private theorem payload_wire_size (left : Nat) (wire : List U8) (valid : payloadValid wire left = true) :
    wire.length = left + 2 * ((left + 15) / 16) := by
  induction left using Nat.strongRecOn generalizing wire with
  | ind left ih =>
    rw [payloadValid.eq_1] at valid
    by_cases empty : left = 0
    · simpa [empty] using valid
    · simp only [empty, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at valid
      obtain ⟨⟨fits, _⟩, tail⟩ := valid
      have tailSize := ih (left - min left 16) (by omega) _ tail
      rw [List.length_drop] at tailSize
      by_cases small : left ≤ 16
      · simp only [Nat.min_eq_left small] at fits tailSize
        omega
      · simp only [Nat.min_eq_right (by omega : 16 ≤ left)] at fits tailSize
        omega

theorem wire_size (wire : List U8) (valid : wireValid wire = true) :
    wire.length = 12 + (wire[0]!.val - 9) + 2 * ((wire[0]!.val - 9 + 15) / 16) := by
  simp only [wireValid, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨header, _⟩, _⟩, payload⟩ := valid
  have size := payload_wire_size _ _ payload
  rw [List.length_drop] at size
  omega

theorem strict_wire_size (data : Slice U8) :
    FormatAFrame.new_strict data ⦃ outcome =>
      match outcome with
      | none => True
      | some frame => 11 ≤ frame.length.val ∧
        data.val.length = frame.length.val + 2 + 2 * ((frame.length.val - 10 + 15) / 16) ⦄ := by
  apply spec_mono (strict_correct data)
  intro outcome matched
  cases outcome with
  | none => trivial
  | some frame =>
    obtain ⟨valid, _, length⟩ := matched
    have size := wire_size data.val valid
    simp only [wireValid, Bool.and_eq_true, decide_eq_true_eq] at valid
    have minimum := valid.1.1.2
    refine ⟨by omega, ?_⟩
    omega

#print axioms strict_wire_size

#print axioms strict_correct

private def en13757_4_annexC1 : List U8 :=
  [0x0F#u8, 0x44#u8, 0xAE#u8, 0x0C#u8, 0x78#u8, 0x56#u8, 0x34#u8, 0x12#u8, 0x01#u8, 0x07#u8,
    0x44#u8, 0x47#u8, 0x78#u8, 0x0B#u8, 0x13#u8, 0x43#u8, 0x65#u8, 0x87#u8, 0x1E#u8, 0x6D#u8]

private theorem accepted (wire : List U8) (bounded : wire.length ≤ Usize.max) (valid : wireValid wire = true) :
    FormatAFrame.new_strict (Slice.from wire bounded) ⦃ output => output.isSome = true ⦄ := by
  apply spec_mono (strict_correct _)
  intro output matched
  have eq : (Slice.from wire bounded).val = wire := by simp
  cases output <;> simp_all [agrees]

theorem en13757_4_annexC1_accepted : FormatAFrame.new_strict (Slice.from en13757_4_annexC1 (by simp [en13757_4_annexC1]; scalar_tac)) ⦃ output =>
    output.isSome = true ⦄ := by
  apply accepted
  unfold wireValid
  apply Bool.and_eq_true_iff.mpr
  constructor
  · decide
  · change payloadValid [0x78#u8, 0x0B#u8, 0x13#u8, 0x43#u8, 0x65#u8, 0x87#u8, 0x1E#u8, 0x6D#u8] 6 = true
    rw [payloadValid.eq_1]
    change (true && blockValid [0x78#u8, 0x0B#u8, 0x13#u8, 0x43#u8, 0x65#u8, 0x87#u8, 0x1E#u8, 0x6D#u8]
      && payloadValid [] 0) = true
    rw [payloadValid.eq_1]
    decide

theorem strict_ci_block (data : Slice U8) :
    FormatAFrame.new_strict data ⦃ outcome =>
      match outcome with
      | none => True
      | some frame => (∃ ci, data.val[12]? = some ci) ∧
        blockValid ((data.val.drop 12).take (min (frame.length.val - 10) 16 + 2)) = true ⦄ := by
  apply spec_mono (strict_correct data)
  intro outcome matched
  cases outcome with
  | none => trivial
  | some frame =>
    obtain ⟨valid, _, length⟩ := matched
    simp only [wireValid, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨⟨_, minimum⟩, _⟩, payload⟩ := valid
    rw [← length] at payload minimum
    rw [payloadValid.eq_1] at payload
    have positive : frame.length.val - 10 ≠ 0 := by omega
    simp only [positive, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at payload
    obtain ⟨⟨fits, crc⟩, _⟩ := payload
    rw [List.length_drop] at fits
    have ciFits : 12 < data.val.length := by omega
    exact ⟨⟨data.val[12], by simp [ciFits]⟩, crc⟩

#print axioms strict_ci_block

theorem header_only_rejected (data : Slice U8) (headerOnly : data.val.length = 12) :
    FormatAFrame.new_strict data ⦃ result => result = none ⦄ := by
  apply spec_mono (strict_wire_size data)
  intro result size
  cases result with
  | none => rfl
  | some frame =>
    obtain ⟨minimum, physicalSize⟩ := size
    omega

#print axioms en13757_4_annexC1_accepted
#print axioms header_only_rejected

end OmsFormatA
