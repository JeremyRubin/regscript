import WalkExecExitCode

/-! Distinguish the back edge from both terminal branches and
  preserve the registers needed to release the owned storage. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

variable {status : Nat}

theorem DequeFrame.resultReg (frame : DequeFrame domain v w caller pc m) (value : Nat) :
    DequeFrame domain v (put w 8 value) caller pc m := by
  refine ⟨frame.sp, frame.top, frame.room, frame.link, ?_, frame.saved⟩
  intro k quiet ne free
  have diff : k ≠ 8 := by intro eq; subst k; exact free (by decide)
  rw [put, if_neg diff]
  exact frame.fixed k quiet ne free

theorem ExecExit.more (code : ExecExit (loadLinked text 0) site) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site+214) w m) (regs : ExecRegs v w owner)
    (status : w 10 = 3) :
    Link.AtPC text domain s (fuel+1) (site+215) w m := by
  apply hit.then_tail image (by decide)
  rw [code.status, status, regs.more, if_neg (by simp)]

theorem AtStatus.final (out : AtStatus text domain s v caller pc m site owner status)
    (code : ExecExit (loadLinked text 0) site) (image : Link.Image text)
    (done : status ≠ 3) :
    ∃ fuel w, Link.AtPC text domain s fuel (if status ≠ 1 then site+262 else site+257) w m ∧
      TableArgs domain v w ∧ DequeFrame domain v w caller pc m ∧ w 9 = owner := by
  obtain ⟨fuel,w,hit,args,frame,regs,value⟩ := out
  have step : Link.AtPC text domain s (fuel+1) (site+255) w m := by
    apply hit.then_tail image (by decide)
    rw [code.status, value, regs.more, if_pos done]
  have last : Link.AtPC text domain s (fuel+1+2) (if status ≠ 1 then site+262 else site+257)
      (put w 11 (rv.plus 0 1)) m := by
    apply step.then_tail image (by decide)
    rw [code.complete, value]
    dsimp only
    rw [show put w 11 (rv.plus 0 1) 11 = 1 from rfl]
    split <;> rfl
  have saved : Restores w (put w 11 (rv.plus 0 1)) := by
    intro k _ quiet
    have free : k ≠ 11 := by simp [volatile] at quiet; omega
    exact if_neg free
  exact ⟨_, _, last, args.restored saved last, frame.steady (.ofRestores saved), regs.owned⟩

def Cleanup (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (v caller : Registers) (pc : Nat) (m : RAM) (site owner : Nat) (ok : Bool) :=
  ∃ fuel t, Link.AtPC text domain s fuel (site+263) t m ∧ DequeFrame domain v t caller pc m ∧
    t 9 = owner ∧ owner < 2^64 ∧ t 8 = ok.toNat

theorem AtStatus.failed (out : AtStatus text domain s v caller pc m site owner status)
    (code : ExecExit (loadLinked text 0) site) (image : Link.Image text)
    (done : status ≠ 3) (bad : status ≠ 1) :
    Cleanup text domain s v caller pc m site owner false := by
  obtain ⟨_, _, step, args, frame, ptr⟩ := out.final code image done
  rw [if_pos bad] at step
  exact ⟨_, _, step.then_tail image (by decide) (code.failed rv _),
    frame.resultReg _, ptr, ptr ▸ args.fits 9, rfl⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
