import WalkExecAllControl
import WalkExecRejectRange

/-! The linked IF either rejects or saves the enclosing range and
  enters exactly the arm selected by the current registers and banks. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

open Verifier CSource.Charge Native.Execute

variable {e : Main} {k parent : Scope} {pos j cursor stop i : Nat} {wire tail body rest : Bytes}
  {s : Cpu} {a z : RAM} {work : Work} {calls : UInt32} {st : State}
  {effects : ReleaseControl.Effects State} {defs : List Routine}
  {l : BatchId.Site} {policy take reader : Nat} {last sel : UInt8}

variable {data : Payload}
  (ctrl : Control e data)
  (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)


private theorem selectedArm (model : MeteredEffects effects) :
    branchAction effects k.ids sel st =
      (testSource st.registers st.banks sel k.ids.head?).bind fun yes =>
        (meteredCost 1 1 st).map fun next => (yes, next) := by
  simp only [branchAction, model.debit, ReleaseMachine.debit, meteredCost, testSource]
  split
  · simp [model.dispatch, model.source, SourceOp.value.release, Option.map_eq_bind,
      Option.bind_assoc]
  simp

include ctrl code

theorem Control.branch {x : BranchPrefix}
    (linked : BranchCode e.text e.bytes e.addr e.start reader)
    (model : MeteredEffects effects) (room : k.depth.branches < RoutineDepth.conditionalLimit)
    (read : x.Read tail)
    (live : e.live (invariant e data) k pos (0x53::sel::tail) st s) :
    Run (e.model (invariant e data) effects defs) s (branchAction effects k.ids sel st)
      (armPost e (invariant e data) k
        (pos+(1+1+Wire.compactWidth x.left+Wire.compactWidth x.right))
        (x.arm true) (x.arm false) x.tail) := by
  obtain ⟨a, work, calls, cursor, h, safe, values⟩ := live
  have running := h.walk.inside (by rw [h.head]; simp)
  rw [(Scope.limits h.root).1] at room
  have reads : ExactReads e.text e.domain e.v a st.registers st.banks :=
    OperandReads.conditions (ctrl.reads values) ctrl.entry
  rw [selectedArm model]
  cases selected : testSource st.registers st.banks sel k.ids.head? with
  | none =>
    exact Link.ThroughMemory.done (h.reject
      (running.invalid code linked ctrl.entry (Scope.deep h.root) room h.head read reads h.idle selected))
  | some yes =>
    have run := running.branchStart (track := True) code linked ctrl.entry (Scope.deep h.root) room
      h.head read (ExactReads.defined reads) selected (fun _ => h.idle)
    rw [ChargedRun, h.balance] at run
    rw [Option.bind_some, meteredCost]
    split
    · rename_i paid
      rw [if_pos paid] at run
      obtain ⟨z, writes, after, idle⟩ := run
      obtain ⟨inside, suffix, valid⟩ := h.walk.1.2.driver.branchSlices (yes := yes) h.head read
      obtain ⟨saved, child, _, back⟩ := k.branch e.activation e.dir pos sel read yes
      let start := pos+(1+1+Wire.compactWidth x.left+Wire.compactWidth x.right)
      let mid := start+(x.arm true).length
      let arm := k.arm (mid+(x.arm false).length) x.tail
      have backing : arm.backed e := by
        refine ⟨safe, ?_⟩
        unfold Main.suffix
        rw [back]
        exact ⟨valid, suffix⟩
      have active := ctrl.advance (cost := 1) (ticks := 1) (parent := arm)
        (j := if yes then start else mid) (rest := x.arm yes) h values writes paid
        (by
          rw [saved, child]
          exact after.cursorDeeper (fun f hf => Nat.lt_succ_of_le (Scope.deep h.root f hf))) h.root backing (by rw [child]; exact inside) (idle trivial)
      cases yes <;> exact Link.ThroughMemory.done active
    · rename_i short
      rw [if_neg short] at run
      exact Link.ThroughMemory.done (h.reject run)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
