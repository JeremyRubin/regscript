import InputCopyRun

/-! From the return of rs_workspace_finish to the caller of verify_input.
  A missing output or either failure leaves all caller bytes alone. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w u caller : Registers} {pc base start fuel out : Nat} {ok : Bool}
variable {valid finished : Bool}

structure Epilogue (code : List Insn) (start : Nat) : Prop where
  decision : DecisionCode code start
  copy : CopyCode code start
  pop : ReturnCode code start

def published (m : RAM) (base out : Nat) (ok : Bool) :=
  if out = 0 ∨ ok = false then m else copyResult m base out

def Output (base out : Nat) := out ≠ 0 → out+20 ≤ 2^64 ∧ (out+20 ≤ base ∨ base+496 ≤ out)

theorem Epilogue.run (code : Epilogue (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+289) w m)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (work : w 10 = finished.toNat) (deque : w 8 = valid.toNat)
    (dest : readLE m 8 (base+16) = out) (safe : Output base out) :
    let ok := finished && valid
    ∃ t, Preserved caller t ∧ t 10 = ok.toNat ∧
      Link.AtPC text domain s (fuel+27) pc t (published m base out ok) := by
  obtain ⟨t, held, bit, next⟩ := code.decision.run image hit stack fixed work deque dest
  dsimp only [published]
  split at next
  · rename_i skip
    rw [if_pos skip]
    obtain ⟨u, regs, value, ret⟩ := code.pop.run image next stack held bit
    refine ⟨u, regs, value, ?_⟩
    have step := ret.weaken 13
    rwa [show 13+(fuel+4+10) = fuel+27 by omega] at step
  rename_i pass
  rw [if_neg pass]
  obtain ⟨room, apart⟩ := safe (not_or.mp pass).1
  obtain ⟨u, regs, one, copied⟩ := code.copy.run image next stack held dest room apart
  have saved : Stack domain base caller pc (copyResult m base out) :=
    stack.keep fun k lo hi => copyResult.keep (by omega)
  have success : (finished && valid) = true := by
    cases h : (finished && valid)
    · exact ((not_or.mp pass).2 h).elim
    · rfl
  have verdict : u 17 = (finished && valid).toNat := by rw [success]; exact one
  exact code.pop.run image copied saved regs verdict

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
