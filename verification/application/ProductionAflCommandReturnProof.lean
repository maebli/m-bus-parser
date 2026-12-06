import WiredAflNestedProof
import WiredSelectApplicationProof
import WiredResetSubcode

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_core
open ProductionApplicationEntry

namespace ProductionWiredAflCommands

abbrev Application := core.result.Result UserDataBlock ApplicationLayerError

inductive Command where
  | reset | sendData | selectAddress | noTransport

def Command.ci : Command → U8
  | .reset => 0x50#u8
  | .sendData => 0x51#u8
  | .selectAddress => 0x52#u8
  | .noTransport => 0x78#u8

def failure (command : Command) (input : Slice U8) : ApplicationLayerError :=
  match command with
  | .reset => if input.val.length = 1 ∧ allowsEmptyReset = false then .InsufficientData else ProductionAflFinish.Failure
  | .selectAddress => if input.len = 9#usize then ProductionAflFinish.Failure else .InvalidDataLength 9#usize input.len
  | _ => ProductionAflFinish.Failure

private def finished (outer : Slice U8) (result : Application) : Application :=
  match result with
  | .Err error => .Err error
  | .Ok block => ProductionAflFinish.attach outer block

private theorem reset_total (byte : U8) : ∃ code, ApplicationResetSubcode.from byte = ok code := by
  have total := ProductionResetSubcode.subcode_exact byte
  cases got : ApplicationResetSubcode.from byte with
  | div => simp [got] at total
  | vis _ _ => simp [got] at total
  | ret code => exact ⟨code, rfl⟩

private theorem select_result (outer input : Slice U8) (strict : Bool) (tail : List U8)
    (bytes : input.val = 0x52#u8 :: tail) :
    (do let decoded ← UserDataBlock.parse input strict; ok (finished outer decoded)) =
      ok (.Err (failure .selectAddress input)) := by
  by_cases exactLength : input.len = 9#usize
  · have width : tail.length = 8 := by
      have size := congrArg UScalar.val exactLength
      simpa [Slice.len, bytes] using size
    obtain ⟨a,b,c,d,m0,m1,v,t,list⟩ : ∃ a b c d m0 m1 v t, tail = [a,b,c,d,m0,m1,v,t] := by
      iterate 8 (rcases tail with _ | ⟨_, tail⟩; · simp at width)
      have empty : tail = [] := List.eq_nil_of_length_eq_zero (by simpa using width)
      simp [empty]
    subst tail
    rw [ProductionSelect.mask_exact input strict _ _ _ _ _ _ _ _ bytes]
    simp [finished, ProductionAflFinish.attach, failure, exactLength]
  · have wrong : input.val.length ≠ 9 := fun same => exactLength (UScalar.eq_of_val_eq same)
    rw [ProductionSelect.length_error input strict tail bytes wrong]
    simp [finished, failure, exactLength]

theorem command_result (outer input : Slice U8) (strict : Bool) (command : Command)
    (tail : List U8) (bytes : input.val = command.ci :: tail) :
    (do let decoded ← ProductionAflNested.inner input strict; ok (finished outer decoded)) =
      ok (.Err (failure command input)) := by
  cases command with
  | selectAddress =>
    rw [← ProductionAflNested.inner_exact input strict 0x52#u8 (by simp [bytes, Command.ci]) (by decide)]
    exact select_result outer input strict tail bytes
  | reset =>
    have selected : controlOutcome input 0x50#u8 = ok (.Ok .ResetAtApplicationLevel) := rfl
    cases tail with
    | nil => cases flag : allowsEmptyReset <;>
      simp [ProductionAflNested.inner, bytes, Command.ci, selected, route, emptyReset, flag,
        finished, ProductionAflFinish.attach, failure]
    | cons byte rest =>
      obtain ⟨code, decoded⟩ := reset_total byte
      simp [ProductionAflNested.inner, bytes, Command.ci, selected, route, decoded,
        finished, ProductionAflFinish.attach, failure]
  | sendData =>
    have selected : controlOutcome input 0x51#u8 = ok (.Ok .SendData) := rfl
    simp [ProductionAflNested.inner, bytes, Command.ci, selected, route, finished, ProductionAflFinish.attach, failure]
  | noTransport =>
    have selected : controlOutcome input 0x78#u8 = ok (.Ok .ApplicationLayerNoTransport) := rfl
    simp [ProductionAflNested.inner, bytes, Command.ci, selected, route, finished, ProductionAflFinish.attach, failure]

theorem returns (input : Slice U8) (strict : Bool) (command : Command) (tail : List U8)
    (bytes : input.val = command.ci :: tail) : ∃ result, UserDataBlock.parse input strict = ok result := by
  have finishedRun := command_result input input strict command tail bytes
  have ordinary : command.ci ≠ 0x90#u8 := by cases command <;> decide
  rw [← ProductionAflNested.inner_exact input strict command.ci (by simp [bytes]) ordinary] at finishedRun
  cases run : UserDataBlock.parse input strict <;> simp_all

end ProductionWiredAflCommands
