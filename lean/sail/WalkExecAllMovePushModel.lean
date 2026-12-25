import WalkExecAllSteps
import SourceRead

/-! MOVE to destination 15 invokes the ordinary writer's push arm.
  The source is resolved before charging. The selected bank is always
  zero, and a full bank cannot evict an existing value. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch

def moveToBank (ords : List Nat) (sel : UInt8) (st : State) : Option State := do
  let (_, u) ← (do
    let xs ← ReleaseMachine.source ords.head? sel
    ReleaseMachine.debit (VM.units xs.length)
    ReleaseMachine.write 15 xs : ReleaseMachine.Op Unit) {st with code := []}
  guard u.code.isEmpty
  return u

def PushEffects (effects : ReleaseControl.Effects State) :=
  ∀ (ords : List Nat) (pos : Nat) (sel : UInt8) (st : State),
    effects.ordinary ords pos 0xbf [0x15,sel] st = moveToBank ords sel st

def pushHead (st : State) (xs : Bytes) : Option State :=
  match st.banks with
  | [] => none
  | bank :: banks =>
    if bank.values.length < bank.shape.capacity ∧ bank.shape.accepts xs = true then
      some {st with banks := {bank with values := bank.values ++ [xs]} :: banks}
    else none

theorem pushHead.store (st : State) (xs : Bytes) :
    (do
      let (_, u) ← ReleaseMachine.write 15 xs {st with code := []}
      guard u.code.isEmpty
      return u) = pushHead {st with code := []} xs := by
  unfold ReleaseMachine.write pushHead
  cases st.banks with
  | nil => simp [ReleaseMachine.push, ReleaseMachine.bank, bind, StateT.bind]
  | cons bank banks =>
    have empty (v : State) : (liftM (none : Option (List Bytes)) :
        ReleaseMachine.Op (List Bytes)) v = none := rfl
    by_cases space : bank.values.length < bank.shape.capacity <;>
      cases accepts : bank.shape.accepts xs <;>
      simp [ReleaseMachine.push, ReleaseMachine.bank, ReleaseMachine.setBank,
        BankStorage.push, space, accepts, empty, guard, failure, pure, bind, StateT.bind] <;> rfl

theorem moveToBank.eq (ords : List Nat) (sel : UInt8) (st : State)
    (clean : st.code = []) :
    moveToBank ords sel st = (SourceOp.value st.registers st.banks ords.head? sel).bind fun xs =>
      if VM.units xs.length ≤ st.remaining then
        pushHead {st with remaining := st.remaining-VM.units xs.length} xs
      else none := by
  simp only [moveToBank, bind, StateT.bind, SourceOp.value.release]
  cases SourceOp.value st.registers st.banks ords.head? sel with
  | none => rfl
  | some xs =>
    simp only [Option.map_some, Option.bind_some, ReleaseMachine.debit]
    split
    · let charged := {st with remaining := st.remaining-VM.units xs.length}
      have same : {charged with code := []} = charged := by unfold charged; rw [← clean]
      exact (pushHead.store charged xs).trans (congrArg (fun t => pushHead t xs) same)
    rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
