import ExecPolicyLoad32Code
import BatchDebit
import WalkLoopCharge

/-! The balance is loaded with sign extension, but zero alone takes
  the failure return. Both stores wrap at 32 bits. -/
namespace RegScript.RV64.SailProof.PolicyOp.Load32

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM} {text : List Nat}
  {pc policy take fuel p pos left : Nat} {work : Work} {stream : List UInt8}

private theorem Code.check (code : Code (loadLinked text 0) policy take)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+62) w m)
    (active : Active domain v w pc m) (machine : VerifyMachine domain v m work) :
    Link.AtPC text domain s (fuel+2) (if work.remaining.toNat = 0 then policy+988 else policy+64)
      (put w 10 (rv.signed 32 work.remaining.toNat)) m := by
  have zero : rv.signed 32 work.remaining.toNat = 0 ↔ work.remaining.toNat = 0 := by
    simp only [rv, sx]
    split <;> omega
  have := machine.room
  apply hit.then_segment image (by decide)
  rw [code.balance, active.machine,
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => machine.mapped i (by omega) (by omega)) machine.left ?_
  simp only [zero]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Code.charge (code : Code (loadLinked text 0) policy take)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+62) w m)
    (active : Active domain v w pc m) (machine : VerifyMachine domain v m work) :
    if work.remaining.toNat = 0 then Answer text domain s v pc m false
    else
      let z := receipt v m (bodyCost work 1)
      ∃ t, Active domain v t pc z ∧ Link.AtPC text domain s (fuel+7) (policy+69) t z := by
  have check := code.check image hit active machine
  let t := put w 10 (rv.signed 32 work.remaining.toNat)
  have live : Active domain v t pc m := active.keep (.put_reg _ _ _ rfl) (fun _ _ _ => rfl)
  split
  · rename_i zero
    rw [if_pos zero] at check
    exact live.toFrame.answer layout image check (by unfold t; rw [zero]; rfl)
  rename_i funded
  rw [if_neg funded] at check
  have := machine.room
  have := machine.above
  refine ⟨debited rv t work.spent.toNat, ?_, ?_⟩
  · apply live.keep _ (fun i _ hi => receipt_outside _ _ _ _ (by omega))
    unfold debited
    iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  apply check.then_segment image (k := 5) (by decide)
  have fields (op : Alu) :
      debited op t work.spent.toNat 11 = op.plus (op.signed 32 work.spent.toNat) 1 ∧
      debited op t work.spent.toNat 10 = op.plus (rv.signed 32 work.remaining.toNat) (2^64-1) :=
    ⟨rfl, rfl⟩
  change Link.Reaches _ (runSegment _ _ _ _ t) _ _
  rw [code.debit, live.machine, show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => machine.mapped i (by omega) (by omega)) machine.spent ?_
  dsimp only
  rw [(fields rv).1, (fields rv).2]
  exact Link.Reaches.store (Batch.add_one work.spent)
    (.store (Batch.sub_one work.remaining funded) (.tail _ _ _ _))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Load32
