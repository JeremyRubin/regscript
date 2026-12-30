import ExecPolicyRun

/-! The retired wire headers return SUCCESS in the walker. Their old
    internal policy indices are unassigned and return false without
    reading an operand. -/
namespace RegScript.RV64.SailProof.PolicyOp

noncomputable section

variable {domain : Nat → Prop} {v : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc policy fuel : Nat} {i : Fin 47}

theorem Entry.unassigned (code : Entry (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel policy v m) (stack : Stack domain v pc)
    (index : v 12 = i.val) (table : Target domain (saved v m) policy i 849) :
    Answer text domain s v pc (saved v m) false := by
  obtain ⟨_, active, zero, pop⟩ := code.dispatch image hit stack index table
  obtain ⟨t, kept, status, done⟩ := active.finish code.toLayout image pop
  exact ⟨_, t, kept, status.trans zero, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp
