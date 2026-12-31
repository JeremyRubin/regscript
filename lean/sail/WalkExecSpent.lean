import WalkExecCallee
import WalkExecSourceMain

/-! The directory fee may use the entire balance. The first attempted
  dispatch then fails for every nonempty main, including instructions
  whose funded behavior has no execution proof yet. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open Verifier

theorem SourceExecution.spent {svc : Option Link.Services} {extra : Nat → Prop}
    {domain : Nat → Prop} {v caller : Registers}
    {text bytes : List Nat} {pc site start addr workspace slots width length pos : Nat}
    {program : List UInt8} {dir : ReleaseControl.Directory}
    {calls : UInt32} {m : RAM} {work : CSource.Charge.Work}
    (code : ExecFinish text site start) (debit : Debit (loadLinked text 0) start)
    (entry : DequeCaller domain v caller pc) (more : dir.main ≠ []) :
    SourceExecution svc extra text domain v caller pc site start program dir addr bytes
      (bodyCost work work.remaining.toNat) calls workspace slots width length pos m work none := by
  intro s a owner lengths storage before _ _ _ _ _ _ kept _ _ _ _ _ _ _
  apply Link.ThroughMemory.calls
  apply Link.ThroughMemory.done
  have nonempty : (mainReader dir).pos < (mainReader dir).len :=
    List.length_pos_iff.mpr more
  obtain ⟨z, writes, done⟩ := before.1.depleted code debit entry nonempty (by simp [bodyCost])
  refine ⟨z, done, ?_, by simp⟩
  intro k byte other
  have := byte.stack
  have := byte.machine
  exact (writes k (by omega) (by omega) (by omega) (by omega)).trans (kept k byte other)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
