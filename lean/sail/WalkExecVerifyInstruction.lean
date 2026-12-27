import WalkExecVerifyCall
import WalkExecVerifyMemory

/-! Project the policy reply to a continuing VERIFY cost or the
  failure path. A false value never reaches another instruction. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v w caller : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {site pc addr start owner count reader : Nat}
  {program bs : List UInt8} {work : Work} {calls : UInt32}
  {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
  {x : BranchPrefix} {n len : Nat} {ord : UInt8}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {f : Suspended}
variable {l : Site} {sel : UInt8} {left right mid stop pos compact source : Nat}
  {yes : Bool} {rest body : List UInt8} {z : RAM}
variable {policy take workspace slots width lengths storage : Nat}
  {st : ReleaseMachine.State} {e : ReleaseControl.Effects ReleaseMachine.State}
  {invoke : ReleaseControl.Invoke ReleaseMachine.State} {dir : ReleaseControl.Directory}
  {definition : Option Nat}
open ReleaseBatch
variable {t u r : Registers} {fuel operand : Nat}
  {banks : List ReleaseMachine.Bank} {file : Register → Bytes}

def verifyCost (value : Option (List UInt8)) : Option Nat := do
  let xs ← value
  if ReleaseWords.truth xs then some (VM.units xs.length) else none

def verifyFunded (value : Option (List UInt8)) (balance : Nat) : Option Nat := do
  let n ← verifyCost value
  if balance < n then none else some n

theorem Instruction.verify
    (step : Instruction text domain s v w caller pc m site start owner program count addr bytes
      work calls cur fs 0x52 (sel::bs))
    (code : ControlCode text bytes addr site start l policy take reader)
    (linked : VerifyBlocks text bytes addr policy)
    (entry : DequeCaller domain v caller pc)
    (space : PolicySpace domain v (caller 11) program.length addr bytes.length)
    (head : cur.rest program = sel::bs)
    (reads : OperandReads text domain v m file banks) :
    ∃ a, match verifyFunded (SourceOp.value file banks (currentOrdinal v m) sel)
        work.remaining.toNat with
      | none => RangeWrites v a m ∧ ThroughFree text domain s v caller pc a site owner false
      | some n => ReadStep v a m ∧ AtStatus text domain s v caller pc a site owner 3 ∧
          ExecutionState domain v a (caller 11) program count addr bytes (bodyCost work n) calls
            (cur.afterId program) fs := by
  obtain ⟨t, frame, call, a, same, answer⟩ := step.verifyCall code linked entry space head reads
  obtain ⟨writes, state⟩ := step.state.verifyRead entry space (call.stack entry space)
    call.sp call.reader head same
  have reject {z} (kept : WalkSpills v z m) (failed : PolicyOp.Answer text domain s t
      (start+430) z false) : ThroughFree text domain s v caller pc z site owner false :=
    ((frame.verifyStatus code.effect kept failed).failed code.finish.status code.finish.image
      (by decide) (by decide)).free code.finish.status code.finish.exit code.finish.image
  cases value : SourceOp.value file banks (currentOrdinal v m) sel with
  | none =>
    rw [value] at answer
    exact ⟨a, writes.range, reject writes.spills answer⟩
  | some xs =>
    rw [value] at answer
    dsimp only at answer
    simp only [verifyFunded, verifyCost, bind, Option.bind_some]
    split at answer
    · rename_i short
      cases truth : ReleaseWords.truth xs <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_none, Option.bind_some, short] <;>
        exact ⟨a, writes.range, reject writes.spills answer⟩
    rename_i enough
    obtain ⟨change, kept, done⟩ :=
      state.verifyMeter (next := bodyCost work (VM.units xs.length)) entry call.machine writes
    cases truth : ReleaseWords.truth xs with
    | false =>
      rw [truth] at answer
      exact ⟨_, change.range, reject kept answer⟩
    | true =>
      rw [truth] at answer
      simp only [↓reduceIte, Option.bind_some, if_neg enough]
      exact ⟨_, change, frame.verifyStatus code.effect kept answer, done⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
