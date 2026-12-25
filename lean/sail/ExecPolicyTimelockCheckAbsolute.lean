import ExecPolicyTimelockCheckMath

/-! Both absolute tests reject a final sequence number. The height
  check compares the transaction lock time with the threshold, while
  the time check compares the requested amount. -/
namespace RegScript.RV64.SailProof.PolicyOp.Timelock

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 250000

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {policy pc fuel table amount : Nat} {ctx : VM.Context} {kind : UInt8}

/-- The same epilogue restores s2 on all four paths, even when the
    relative comparison has used it as a scratch register. -/
def Checked (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc policy : Nat) (m : RAM) (result : Bool) :=
  ∃ n u, Frame domain v u pc m ∧ u 10 = result.toNat ∧
    Link.AtPC text domain s n (policy+988) u m

theorem Checked.reject (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+987) w m) (frame : Frame domain v w pc m) :
    Checked text domain s v pc policy m false :=
  ⟨_, _, frame.put 10 _ (by decide), rfl, hit.then_tail image (by decide) (layout.fail rv w)⟩

theorem CheckCode.runHeight (code : CheckCode (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+1050) w m)
    (frame : Frame domain v w pc m) (input : Input domain m table ctx)
    (ptr : w 11 = table) (value : w 12 = amount)
    (seq : w 13 = rv.signed 32 ctx.sequence.toNat) :
    Checked text domain s v pc policy m (allows ctx 0x11 amount) := by
  have first := code.finalHeight rv w
  dsimp only at first
  simp only [seq, show rv.plus 0 (2^64-1) = 2^64-1 by decide, finalSequence] at first
  let t := put w 10 (2^64-1)
  have kept : Frame domain v t pc m := frame.put 10 _ (by decide)
  by_cases final : ctx.sequence.toNat = 0xffffffff
  · rw [if_pos final] at first
    rw [show allows ctx 0x11 amount = false by simp [allows, final]]
    exact Checked.reject layout image (hit.then_tail image (by decide) first) kept
  rw [if_neg final] at first
  have loaded : Link.AtPC text domain s (fuel+2+8) (policy+988) (testHeight rv t ctx.lockTime.toNat) m := by
    have := input.room
    apply (hit.then_tail image (by decide) first).then_segment image (by decide)
    rw [code.absoluteHeight, show put w 10 (2^64-1) 11 = table from ptr,
      show rv.plus table 12 = table+12 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => input.mapped i (by omega) (by omega)) input.lockTime ?_
    exact .tail _ _ _ _
  refine ⟨_, _, ?_, ?_, loaded⟩
  · unfold testHeight
    iterate 7 refine Frame.put ?_ _ _ (by decide)
    exact kept
  rw [testHeight.value _ (show t 12 = amount from value)]
  simp [allows, bne_iff_ne.mpr final]

theorem CheckCode.runTime (code : CheckCode (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+1060) w m)
    (frame : Frame domain v w pc m) (input : Input domain m table ctx)
    (ptr : w 11 = table) (value : w 12 = amount)
    (seq : w 13 = rv.signed 32 ctx.sequence.toNat) :
    Checked text domain s v pc policy m (allows ctx 0x1c amount) := by
  have first := code.threshold rv w
  dsimp only at first
  simp only [value, show rv.plus 499998720 1280 = 500000000 by decide] at first
  let t := put (put (put w 10 499998720) 14 500000000) 10 0
  have kept : Frame domain v t pc m := by
    unfold t
    iterate 3 refine Frame.put ?_ _ _ (by decide)
    exact frame
  by_cases low : amount < 500000000
  · rw [if_pos low] at first
    rw [show allows ctx 0x1c amount = false by simp [allows, Nat.not_le_of_lt low]]
    exact ⟨_, t, kept, rfl, hit.then_tail image (by decide) first⟩
  rw [if_neg low] at first
  have next : Link.AtPC text domain s (fuel+4) (policy+1064) t m :=
    hit.then_tail image (by decide) first
  have second := code.finalTime rv t
  dsimp only at second
  simp only [show t 13 = rv.signed 32 ctx.sequence.toNat from seq,
    show rv.plus 0 (2^64-1) = 2^64-1 by decide, finalSequence] at second
  let u := put t 14 (2^64-1)
  have live : Frame domain v u pc m := kept.put 14 _ (by decide)
  by_cases final : ctx.sequence.toNat = 0xffffffff
  · rw [if_pos final] at second
    rw [show allows ctx 0x1c amount = false by simp [allows, final]]
    exact ⟨_, u, live, rfl, next.then_tail image (by decide) second⟩
  rw [if_neg final] at second
  have loaded : Link.AtPC text domain s (fuel+4+2+4) (policy+988) (testTime rv u ctx.lockTime.toNat) m := by
    have := input.room
    apply (next.then_tail image (by decide) second).then_segment image (by decide)
    rw [code.absoluteTime, show put t 14 (2^64-1) 11 = table from ptr,
      show rv.plus table 12 = table+12 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => input.mapped i (by omega) (by omega)) input.lockTime ?_
    exact .tail _ _ _ _
  refine ⟨_, _, ?_, ?_, loaded⟩
  · unfold testTime
    iterate 3 refine Frame.put ?_ _ _ (by decide)
    exact live
  change rv.xor (rv.ltU ctx.lockTime.toNat (u 12)) 1 = _
  rw [show u 12 = amount from value, compareAmount]
  simp [allows, bne_iff_ne.mpr final, Nat.le_of_not_gt low]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Timelock
