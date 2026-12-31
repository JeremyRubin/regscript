import ExecProductNumberFold
import ExecPolicyNumber

/-! Specialize the numeric width and load proof to the product's
  96-byte frame, preserving both rejection and success paths. -/
namespace RegScript.RV64.SailProof.ProductOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier PolicyOp.Number

namespace NumberCode

variable {domain : Nat → Prop} {v w t : Registers} {m : RAM} {s : Cpu} {text : List Nat}
  {pc product fuel p : Nat} {arg : Operand} {sel : UInt8} {xs : Bytes}

theorem run (code : NumberCode (loadLinked text 0) product arg)
    (layout : Layout (loadLinked text 0) product) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (product+arg.start+11) w m)
    (active : Context domain v w pc m) (tag : readLE m 1 (base v+39) = sel.toNat)
    (span : Span domain v m p xs) :
    match ReleaseWords.numeric sel xs with
    | none => PolicyOp.Answer text domain s v pc m false
    | some x => ∃ n t, Context domain v t pc m ∧ (arg.reg ≠ 19 → t 19 = w 19) ∧
        t 20 = w 20 ∧ (arg.reg ≠ 21 → t 21 = w 21) ∧ t arg.reg = x.toNat ∧
        Link.AtPC text domain s n (product+arg.done) t m := by
  have := active.stack.top
  have := active.stack.fits 2
  have input : Input domain (w 2) 16 m p xs := by
    rw [active.sp]
    exact ⟨by omega, fun k lo hi => active.stack.mapped k (by omega) (by omega),
      span.pointer, span.size, span.value⟩
  have result := code.convert image hit
    (by change w 2+39 < 2^64; rw [active.sp]; omega)
    (by
      change Mapped domain 1 (w 2+39)
      rw [active.sp]
      exact fun k lo hi => active.stack.mapped k (by omega) (by omega))
    (sel := sel) (by rw [active.sp]; exact tag) input
  cases eq : ReleaseWords.numeric sel xs with
  | none =>
    rw [eq] at result
    obtain ⟨_, t, saved, atFail⟩ := result
    exact (active.toFrame.keep saved (fun _ _ _ => rfl)).abort layout image atFail
  | some x =>
    rw [eq] at result
    obtain ⟨n, t, saved, atDone⟩ := result
    obtain ⟨held, third, low, first, value⟩ := active.number saved arg x.toNat
    exact ⟨n, _, held, third, low, first, value, atDone⟩

end NumberCode

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ProductOp
