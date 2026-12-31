import ExecProductNumberCode
import ExecPolicyNumberFold

/-! Reading the first addend reuses s3. Both product limbs must
  survive the two addend reads in s4 and s5. -/
namespace RegScript.RV64.SailProof.ProductOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem Context.number {domain : Nat → Prop} {v w t : Registers} {m : RAM} {pc : Nat}
    (active : Context domain v w pc m) (saved : Preserved w t) (arg : Operand) (x : Nat) :
    let u := put t arg.reg x
    Context domain v u pc m ∧ (arg.reg ≠ 19 → u 19 = w 19) ∧ u 20 = w 20 ∧
      (arg.reg ≠ 21 → u 21 = w 21) ∧ u arg.reg = x := by
  have held : Context domain v t pc m := ⟨active.toFrame.keep saved (fun _ _ _ => rfl),
    (saved 9 rfl).trans active.machine, (saved 8 rfl).trans active.dest,
    (saved 18 rfl).trans active.reader⟩
  refine ⟨?_, fun ne => (if_neg ne.symm).trans (saved 19 rfl), ?_,
    fun ne => (if_neg ne.symm).trans (saved 21 rfl), if_pos rfl⟩
  · cases arg <;> exact ⟨held.toFrame.put _ _ (by decide), held.machine, held.dest, held.reader⟩
  cases arg <;> exact saved 20 rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ProductOp
