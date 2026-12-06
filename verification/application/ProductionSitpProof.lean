import ProductionMessagePublic
import WireBytes

open Aeneas Aeneas.Std Result WP m_bus_application_layer sitp m_bus_core application_message

namespace ProductionSitp

abbrev Parsed (α : Type) := core.result.Result α ApplicationLayerError

structure Fields where
  blockId : U8
  blockControl : U8
  recipient : U8
  selector : U8
  keyId : U8
  keyVersion : U8
  body : List U8

def fieldsOf (block : SitpBlock) : Fields :=
  ⟨block.block_id, block.block_control, block.recipient, block.data_selector, block.key_id,
    block.key_version, block.body.val⟩

def actual : Option (Parsed SitpBlock) × SitpBlocks → Option (Parsed Fields) × List U8
  | (some (.Ok block), cursor) => (some (.Ok (fieldsOf block)), cursor.val)
  | (some (.Err error), cursor) => (some (.Err error), cursor.val)
  | (none, cursor) => (none, cursor.val)

abbrev terminal (wire : List U8) : Prop := wire = [] ∨ wire = [0#u8, 0#u8]

def readFields (fields rest : List U8) : Option (Parsed Fields) × List U8 :=
  match fields with
  | id :: control :: recipient :: selector :: key :: version :: body =>
    (some (.Ok ⟨id, control, recipient, selector, key, version, body⟩), rest)
  | _ => (some (.Err (.InvalidPayload (toStr "SITP block length"))), [])

def expected (wire : List U8) : Option (Parsed Fields) × List U8 :=
  if terminal wire then (none, [])
  else match wire with
  | low :: high :: rest =>
    let size := low.val + 256 * high.val
    if rest.length < size then (some (.Err .InsufficientData), [])
    else readFields (rest.take size) (rest.drop size)
  | _ => (some (.Err .InsufficientData), [])

private theorem terminal_exact (input : Slice U8) :
    proof_sitp_terminal input = ok (decide (terminal input.val)) := by
  rcases wire : input.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
  all_goals simp [proof_sitp_terminal, core.slice.Slice.is_empty, terminal, wire, Slice.index_usize]
  by_cases zero : a = 0#u8 <;> simp_all

attribute [local simp] core.slice.Slice.is_empty

noncomputable abbrev next :=
  SitpBlocks.Insts.CoreIterTraitsIteratorIteratorResultSitpBlockApplicationLayerError.next

private theorem empty_slice : (Std.Array.empty U8).val = [] := rfl

set_option linter.unusedSimpArgs false in
theorem next_correct (input : SitpBlocks) :
    next input ⦃ result => actual result = expected input.val ⦄ := by
  unfold next SitpBlocks.Insts.CoreIterTraitsIteratorIteratorResultSitpBlockApplicationLayerError.next expected
  simp [terminal_exact, lift]
  by_cases stop : terminal input.val
  · simp [stop, spec_ok, actual, empty_slice]
  · simp only [stop, decide_false, Bool.false_eq_true, ↓reduceIte]
    rcases wire : input.val with _ | ⟨low, _ | ⟨high, rest⟩⟩
    · simp [terminal, wire] at stop
    · simp [wire, spec_ok, actual, empty_slice]
    · simp [wire, Slice.index_usize, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
      let length := core.num.U16.from_le_bytes (Array.make 2#usize [low, high])
      have measured : length.val = low.val + 256 * high.val := by
        simpa [length, lift, spec_ok] using WireBytes.littleEndianWord low high
      change (if rest.length < length.val then _ else _) ⦃ _ ⦄
      rw [measured]
      by_cases wide : rest.length < low.val + 256 * high.val
      · simp [wide, spec_ok, actual, empty_slice]
      · simp only [wide, ↓reduceIte]
        have bound : UScalar.cast .Usize length ≤ (input.drop 2#usize).length := by
          simpa [wire, core.convert.num.FromUsizeU16.from_val_eq, measured] using Nat.le_of_not_lt wide
        apply spec_bind (core.slice.Slice.split_at.spec _ _ bound)
        rintro ⟨fields, next⟩ ⟨_, _, before, after⟩
        simp [wire, core.convert.num.FromUsizeU16.from_val_eq, measured] at before after
        rw [← before, ← after]
        rcases layout : fields.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ |
          ⟨e, _ | ⟨f, tail⟩⟩⟩⟩⟩⟩
        all_goals simp [layout, readFields, Slice.index_usize, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
          spec_ok, actual, fieldsOf, empty_slice]

        have enough : ¬tail.length + 1 + 1 + 1 + 1 + 1 + 1 < 6 := by omega
        simp [enough, spec_ok, actual, fieldsOf, Slice.drop, layout]

theorem shorter (wire rest : List U8) (block : Fields)
    (returned : expected wire = (some (.Ok block), rest)) : rest.length < wire.length := by
  unfold expected at returned
  split at returned
  · cases returned
  · split at returned
    · dsimp only at returned
      split at returned
      · cases returned
      · unfold readFields at returned
        split at returned
        · cases returned
          simp
          omega
        · cases returned
    · cases returned

def scan (wire : List U8) : Parsed Unit :=
  match _step : expected wire with
  | (none, _) => .Ok ()
  | (some (.Err error), _) => .Err error
  | (some (.Ok _block), rest) => scan rest
termination_by wire.length
decreasing_by exact shorter wire rest _block _step

attribute [local simp] core.option.Option.ok_or
  core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.convert.FromSame.from spec_ok

theorem scan_correct (input : SitpBlocks) :
    proof_sitp_remaining input ⦃ output => output = scan input.val ⦄ := by
  unfold proof_sitp_remaining proof_sitp_remaining_loop
  apply loop.spec_decr_nat (fun cursor : SitpBlocks => cursor.val.length)
    (fun cursor => scan cursor.val = scan input.val)
  · intro cursor invariant
    unfold proof_sitp_remaining_loop.body
    apply spec_bind (next_correct cursor)
    rintro ⟨item, rest⟩ observed
    cases item with
    | none =>
      have stopped : scan cursor.val = .Ok () := by rw [scan, observed.symm]; rfl
      simp [← invariant, stopped]
    | some decoded =>
      cases decoded with
      | Err error =>
        have failed : scan cursor.val = .Err error := by rw [scan, observed.symm]; rfl
        simp [← invariant, failed]
      | Ok block =>
        have accepted : expected cursor.val = (some (.Ok (fieldsOf block)), rest.val) := observed.symm
        have retry : scan cursor.val = scan rest.val := by rw [scan, accepted]
        simp [shorter _ _ _ accepted, ← retry, invariant]
  · rfl

inductive Message where
  | single (block : Fields)
  | multiple (wire : List U8)

def messageOf : Parsed ApplicationPayload → Option (Parsed Message)
  | .Err error => some (.Err error)
  | .Ok (.SecurityTransfer id control recipient selector key version body) =>
    some (.Ok (.single ⟨id, control, recipient, selector, key, version, body.val⟩))
  | .Ok (.SecurityTransferBlocks wire) => some (.Ok (.multiple wire.val))
  | _ => none

def expectedMessage (wire : List U8) : Parsed Message :=
  match expected wire with
  | (none, _) => .Err .InsufficientData
  | (some (.Err error), _) => .Err error
  | (some (.Ok block), rest) =>
    match expected rest with
    | (none, _) => .Ok (.single block)
    | (some (.Err error), _) => .Err error
    | (some (.Ok _), tail) =>
      match scan tail with
      | .Err error => .Err error
      | .Ok _ => .Ok (.multiple wire)

set_option linter.unusedSimpArgs false in
theorem parse_correct (payload : Slice U8) :
    parse_sitp payload ⦃ returned => messageOf returned = some (expectedMessage payload.val) ⦄ := by
  unfold parse_sitp
  simp only [SitpBlocks.new, bind_ok]
  apply spec_bind (next_correct payload)
  rintro ⟨item, rest⟩ observed
  cases item with
  | none =>
    simp [expectedMessage, ← observed, actual, messageOf]
  | some result =>
    cases result with
    | Err error =>
      simp [expectedMessage, ← observed, actual, messageOf]
    | Ok first =>
      simp [expectedMessage, ← observed, actual]
      apply spec_bind (next_correct rest)
      rintro ⟨item, tail⟩ later
      cases item with
      | none =>
        simp [← later, actual, messageOf, fieldsOf]
      | some result =>
        cases result with
        | Err error => simp [← later, actual, messageOf]
        | Ok _ =>
          simp [← later, actual]
          apply spec_bind (scan_correct tail)
          rintro result rfl
          cases scan tail.val <;> simp [messageOf]

#print axioms parse_correct
#print axioms scan_correct
#print axioms shorter

#print axioms next_correct

end ProductionSitp
