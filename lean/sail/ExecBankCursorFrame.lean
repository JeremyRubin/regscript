import ExecPolicyVerifyExit

/-! The release rs_cursor is a leaf and preserves its return link. -/
namespace RegScript.RV64.SailProof.BankOp.Cursor

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {v w : Registers} {pc : Nat}

structure Frame (v w : Registers) (pc : Nat) : Prop where
  kept : Preserved v w
  link : w 1 = address pc
  fits : address pc < 2^64

theorem Frame.put (h : Frame v w pc) (i x : Nat) (ok : volatile i = true) :
    Frame v (RV64.put w i x) pc := by
  refine ⟨?_, ?_, h.fits⟩
  · intro j quiet
    exact (if_neg (show j ≠ i by rintro rfl; simp [quiet] at ok)).trans (h.kept j quiet)
  exact (if_neg (show 1 ≠ i by rintro rfl; contradiction)).trans h.link

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Cursor
