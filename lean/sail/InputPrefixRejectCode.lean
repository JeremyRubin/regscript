import InputPrefixGate

/-! Early size failures precede the first stack adjustment. The verifier
  returns directly to its caller without a register restore. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {r w t : Registers} {start fuel len stream wire bytes callback : Nat}

def refusalRegs (op : Alu) (w : Registers) :=
  put (put w 17 (op.plus 0 0)) 10 (op.plus (op.plus 0 0) 0)

def PrefixRejectCode (code : List Insn) (start : Nat) :=
  ∀ op w, runSegment code op 3 (start+100) w =
    dispatch code.length (jalrTarget (w 1) 0) (refusalRegs op w) (runSegment code op 0)

theorem PrefixRejectCode.run {pc : Nat} (code : PrefixRejectCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+100) w m)
    (kept : Preserved r w) (link : r 1 = address pc) (fits : r 1 < 2^64) :
    ∃ t, Link.AtPC text domain s (fuel+3) pc t m ∧ Preserved r t ∧ t 10 = 0 := by
  have result : Preserved r (refusalRegs rv w) :=
    (kept.trans (.put_reg _ 17 _ rfl)).trans (.put_reg _ 10 _ rfl)
  refine ⟨_, ?_, result, rfl⟩
  apply hit.then_segment image (by decide)
  rw [link] at fits
  rw [code rv w, kept 1 rfl, link, target_aligned fits (by unfold address origin; omega),
    dispatch_zero]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
