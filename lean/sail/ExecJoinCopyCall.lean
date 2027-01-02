import ExecJoinSelect
import PolicyDataRead

/-! The scalar arm borrows a source through the policy kernel. Its
  frame is strictly below the extension frame, and both saved callers
  survive the nested writer on either return status. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Join

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open Verifier WalkBatch

variable {domain : Nat → Prop} {s : Cpu} {v w t u : Registers} {m a : RAM}
  {text : List Nat} {pc start policy operand writer fuel p : Nat} {xs : Bytes}

structure CopyCall (domain : Nat → Prop) (v t : Registers) (pc start : Nat) (m : RAM) :
    Prop extends Frame domain v t pc m where
  fits : ∀ i, t i < 2^64
  link : t 1 = address (start+130)
  machine : t 10 = v 10
  reader : t 11 = v 11
  kind : t 12 = 21
  dest : t 13 = v 13

theorem CopyCode.enter (code : CopyCode (loadLinked text 0) start policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+124) w m)
    (active : Tagged domain v w pc m 1) :
    ∃ t, CopyCall domain v t pc start m ∧ Link.AtPC text domain s (fuel+6) policy t m := by
  let args := put (put (put (put w 12 21) 10 (rv.plus (w 8) 0))
      11 (rv.plus (w 18) 0)) 13 (rv.plus (w 9) 0)
  let t := put args 1 (address (start+130))
  have done : Link.AtPC text domain s (fuel+6) policy t m :=
    hit.then_tail image (by decide) (code.call w)
  have frame : Frame domain v t pc m := by
    unfold t args
    iterate 5 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  refine ⟨t, ⟨frame, PolicyOp.Size.AtWord.fits done active.stack.fits ?_, rfl, ?_, ?_, rfl, ?_⟩, done⟩
  · intro i other
    exact frame.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)
  · change rv.plus (w 8) 0 = _
    rw [active.machine]; exact Nat.mod_eq_of_lt (active.stack.fits _)
  · change rv.plus (w 18) 0 = _
    rw [active.reader]; exact Nat.mod_eq_of_lt (active.stack.fits _)
  change rv.plus (w 9) 0 = _
  rw [active.dest]; exact Nat.mod_eq_of_lt (active.stack.fits _)

theorem CopyCall.resume {ok : Bool}
    (active : CopyCall domain v t pc start m)
    (code : CopyCode (loadLinked text 0) start policy)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (answer : PolicyOp.Answer text domain s t (start+130) a ok)
    (same : ∀ i, base v+3800 ≤ i → i < v 2 → a i = m i) :
    PolicyOp.Answer text domain s v pc a ok := by
  obtain ⟨_, _, kept, status, hit⟩ := answer
  obtain ⟨_, saved, bit, done⟩ :=
    (active.keep kept same).finish layout image (hit.then_tail image (by decide) (code.resume _))
  exact ⟨_, _, saved, bit.trans status, done⟩

theorem copyReturn {ok : Bool}
    (write : PolicyOp.Move.Write domain t u (start+130) policy m p xs)
    (code : PolicyOp.Move.Code (loadLinked text 0) policy operand writer)
    (layout : PolicyOp.Layout (loadLinked text 0) policy) (image : Link.Image text)
    (result : Batch.CallResult text domain s u (policy+760) a ok)
    (same : ∀ i, u 2 ≤ i → i < t 2 → a i = m i) :
    PolicyOp.Answer text domain s t (start+130) a ok := by
  obtain ⟨_, _, kept, status, hit⟩ := result
  have frame := write.keep kept (a := a) (fun i lo hi => same i (by rw [write.sp]; omega) hi)
  exact code.finish layout image hit frame status

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Join
