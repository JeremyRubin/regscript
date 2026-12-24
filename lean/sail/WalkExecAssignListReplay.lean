import WalkExecAssigns

/-! Split release replay at the end of a packed MOVE prefix.
  Each MOVE consumes three bytes, one dispatch and a length-based debit.
  On success the continuation sees the last write to each register. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch

variable {code bs : Bytes} {file final : Register → Bytes} {width price n fuel pos depth : Nat}
  {st : ReleaseMachine.State} {dir : ReleaseControl.Directory} {ords : List Nat}
  {e : ReleaseControl.Effects ReleaseMachine.State}
  {call : ReleaseControl.Invoke ReleaseMachine.State}

theorem Assigns.tailRoom (seq : Assigns width code bs file final price n) :
    bs.length ≤ code.length-n := by
  induction seq with
  | done => exact Nat.le_refl _
  | step => simp only [List.length_cons]; omega

theorem Assigns.replay (seq : Assigns width code bs file final price n)
    (model : MeteredEffects e) (effect : CopyEffects e)
    (definition : Option Nat) (d : ReleaseControl.Depth)
    (room : code.length ≤ fuel) (clean : st.code = []) (regs : st.registers = file) :
    ReleaseReplay.range dir definition e call fuel pos d code ords depth st =
      (meteredCost price n {st with registers := final}).bind
        (ReleaseReplay.range dir definition e call (fuel-n) (pos+3*n) d bs ords depth) := by
  induction seq generalizing st pos fuel with
  | done => simp [meteredCost, ← regs]
  | @step b sel rest tail file final xs price n family dst value _ ih =>
    subst file
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      rw [model.copyRange effect family dst value _ _ _ _ _ _ _ clean, meteredCost]
      split
      · rename_i paid
        change 1+VM.units xs.length ≤ st.remaining at paid
        rw [Option.bind_some, ih (fuel := fuel) (st := {st with
          remaining := st.remaining-(1+VM.units xs.length)
          dispatched := st.dispatched+1
          registers := copyFile st.registers b xs})
          (by simp only [List.length_cons] at room; omega) clean rfl]
        simp only [meteredCost, Nat.sub_sub, Nat.add_sub_add_right,
          show price ≤ st.remaining-(1+VM.units xs.length) ↔
            1+VM.units xs.length+price ≤ st.remaining by omega,
          show pos+3+3*n = pos+3*(n+1) by omega,
          show st.dispatched+1+n = st.dispatched+(n+1) by omega]
      rename_i short
      change ¬1+VM.units xs.length ≤ st.remaining at short
      simp [meteredCost, show ¬1+VM.units xs.length+price ≤ st.remaining by omega]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
