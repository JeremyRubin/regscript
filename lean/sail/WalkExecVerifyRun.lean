import WalkExecVerifyInstruction
import WalkExecBranchRun

/-! Combine VERIFY's dispatch and byte charges. A missing or
  false operand rejects at every budget, including zero. -/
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

theorem ReadStep.inactive (same : ReadStep v a m) (entry : DequeCaller domain v caller pc)
    (idle : Inactive v m ids) : Inactive v a ids := by
  have := entry.top
  have := entry.high
  have := entry.machine
  exact fun empty => (read_same _ _ (fun k lo hi =>
    same k (by omega) (by omega) (by omega))).trans (idle empty)

theorem AtRange.verify
    (before : AtRange text domain s v caller pc site start owner program count addr bytes
      cur fs frames ids m work calls)
    (code : ControlCode text bytes addr site start l policy take reader)
    (linked : VerifyBlocks text bytes addr policy)
    (entry : DequeCaller domain v caller pc)
    (space : PolicySpace domain v (caller 11) program.length addr bytes.length)
    (deep : ∀ f ∈ fs, f.depth < cur.depth)
    (head : cur.rest program = 0x52::sel::bs)
    (reads : OperandReads text domain v m file banks) (idle : Inactive v m ids) :
    match verifyCost (SourceOp.value file banks ids.head? sel) with
    | none => FailedRange text domain s v caller pc m site owner
    | some n => ChargedRun text domain s v caller pc m site owner work calls (1+n) 1
        (fun a u c => AtRange text domain s v caller pc site start owner program count addr bytes
          ((cur.afterId program).afterId program) fs frames ids a u c ∧ Inactive v a ids) := by
  by_cases empty : work.remaining.toNat = 0
  · have size := before.1.2.driver.unread
    rw [head, List.length_cons] at size
    have reject := before.1.depleted code.finish code.headers.cost entry (by omega) empty
    split
    · exact reject
    rwa [ChargedRun, if_neg (by omega)]
  obtain ⟨_, a, step, paid, live⟩ :=
    before.1.paid code.headers entry before.2 head (effectPending verifyHandled) empty
  obtain ⟨z, answer⟩ := step.verify code linked entry space (Suspended.rest_after head)
    (reads.keep paid.control.range)
  rw [paid.ordinal entry, before.2.ordinal idle, verifyFunded, unit_remaining empty] at answer
  cases cost : verifyCost (SourceOp.value file banks ids.head? sel) with
  | none =>
    rw [cost] at answer
    exact ⟨z, answer.1.trans paid.control.range, answer.2⟩
  | some n =>
    simp only [cost, bind, Option.bind_some] at answer
    simp only [ChargedRun]
    split
    · rw [if_neg (by omega)] at answer
      obtain ⟨writes, status, state⟩ := answer
      have done : ReadStep v z m :=
        fun k sp pos fee => (writes k sp pos fee).trans (paid k (by omega) pos fee)
      have charge : bodyCost (Batch.unitCost work) n = bodyCost work (1+n) :=
        bodyCost.add work 1 n
      rw [charge] at state
      have loop := status.more code.driver.status code.driver.image
      exact ⟨z, done.range, ⟨loop.nested code.driver entry state deep, live.read entry writes rfl⟩,
        done.inactive entry idle⟩
    rw [if_pos (by omega)] at answer
    exact ⟨z, answer.1.trans paid.control.range, answer.2⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
