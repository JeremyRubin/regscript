import ExecBaseByte
import ExecPolicyVerifyExit

/-! Shared volatile-register updates and failure exit in rs_base_op. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc start fuel : Nat}

theorem ByteCaller.temp (active : ByteCaller domain v w pc m)
    (reg val : Nat) (ok : volatile reg = true ∨ reg = 1) :
    ByteCaller domain v (put w reg val) pc m := by
  rcases ok with live | rfl
  · have keep : Preserved w (put w reg val) := .put_reg _ _ _ live
    exact ⟨active.put reg val (.inl live), (keep 8 rfl).trans active.machine,
      (keep 9 rfl).trans active.dest, (keep 18 rfl).trans active.reader⟩
  exact ⟨active.put _ _ (by decide), active.machine, active.dest, active.reader⟩

theorem ByteCaller.failed (active : ByteCaller domain v w pc m)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+739) w m) (zero : w 10 = 0) :
    PolicyOp.Answer text domain s v pc m false := by
  obtain ⟨_, held, bit, done⟩ := active.finish layout image hit
  exact ⟨_, _, held, bit.trans zero, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
