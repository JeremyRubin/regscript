import ExecPolicyPairEqualCharge
import ExecPolicyPairEqualFinish
import ExecPolicyPairPaid

/-! Run EQUAL from the return of the second source reader to rejection
  or the packed Boolean writer, retaining both operands across payment. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc policy fuel p q putBool : Nat} {work : Work} {xs ys : Bytes}

theorem EqualCode.run (code : EqualCode (loadLinked text 0) policy)
    (finish : EqualFinish (loadLinked text 0) policy)
    (writer : Unary.Code (loadLinked text 0) policy putBool)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+488) w m)
    (active : Active domain v w pc m) (data : VerifyMachine domain v m work)
    (first : Span domain v m 16 p xs) (second : Span domain v m 560 q ys)
    (limit : max xs.length ys.length ≤ 520) :
    let fee := VM.units (max xs.length ys.length)
    if work.remaining.toNat < fee then Answer text domain s v pc m false
    else EqualOutput text domain s v pc policy putBool (receipt v m (bodyCost work fee)) xs ys := by
  have run := code.charge layout image hit active data first second limit
  dsimp only at run ⊢
  split
  · rename_i short
    rw [if_pos short] at run
    exact run
  rename_i enough
  rw [if_neg enough] at run
  obtain ⟨_, _, kept, size, _, next⟩ := run
  exact finish.run writer image kept (first.paid active.stack.top data.above (by decide) _)
    (second.paid active.stack.top data.above (by decide) _) size next

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair
