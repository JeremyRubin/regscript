import InputDebitPay

/-! The insufficient-budget branch finalizes the workspace before
  returning false. The verdict is independent of the workspace error flag. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w u caller : Registers} {pc base start fuel out : Nat} {ok : Bool}
variable {helper deque len wire p : Nat} {ticks : UInt32}

theorem DebitCode.rejectRun (code : DebitCode (loadLinked text 0) start deque helper)
    (ret : ReturnCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+261) w m)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w) :
    ∃ t, Preserved caller t ∧ t 10 = 0 ∧ Link.AtPC text domain s (fuel+11) pc t m := by
  have next := hit.then_tail image (by decide) (code.reject rv w)
  exact ret.run image next stack (fixed.write _ _ (by decide)) (ok := false) rfl

theorem DebitCode.shortRun (code : DebitCode (loadLinked text 0) start deque helper)
    (work : WorkspaceCode (loadLinked text 0) helper) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+258) w m)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (bounds : ∀ i, caller i < 2^64) (workspace : readLE m 8 (base+32) = p)
    (resident : Resident domain base p m) :
    ∃ t a, Fixed base caller t ∧ (∀ k, (k < base-48 ∨ base ≤ k) → a k = m k) ∧
      Link.AtPC text domain s (fuel+24) (start+261) t a := by
  have loaded : Link.AtPC text domain s (fuel+1) (start+259) (put w 10 p) m := by
    have := stack.top
    have := stack.room
    apply hit.then_segment image (k := 1) (by decide)
    rw [code.short, fixed.sp, show rv.plus base 32 = base+32 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun k lo hi => stack.mapped k (by omega) (by omega)) workspace
      (Link.Reaches.tail _ _ _ _)
  let u := put (put w 10 p) 1 (address (start+261))
  have called : Link.AtPC text domain s (fuel+3) helper u m :=
    loaded.then_tail image (by decide) (Replay.direct_call code.finish _)
  have held : Fixed base caller u := (fixed.write 10 p (by decide)).link _
  have data : Resident domain (u 2) (u 10) m := by rw [held.sp]; exact resident
  obtain ⟨t, regs, _, next⟩ := work.run image called data (held.fits bounds called)
    (pc := start+261) rfl
  refine ⟨t, _, held.preserved regs, ?_, next⟩
  intro k lo
  exact saved.keep (by rw [held.sp]; exact lo) data.space

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
