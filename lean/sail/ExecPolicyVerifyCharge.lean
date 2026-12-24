import ExecPolicyVerifyPrice

/-! Finish VERIFY from a resolved operand. Only the meter changes
  before the policy code reads the borrowed bytes. -/
namespace RegScript.RV64.SailProof.PolicyOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel source operand addr p len : Nat}
  {sel : UInt8} {bs : List UInt8}

open WalkBatch CSource.Charge

variable {work : Work} {n : Nat}

structure VerifyMachine (domain : Nat → Prop) (v : Registers) (m : RAM) (work : Work) : Prop where
  above : v 2 ≤ v 10
  room : v 10+360 ≤ 2^64
  mapped : Mapped domain 360 (v 10)
  packed : readLE m 8 (v 10+352) ≠ 0
  spent : readLE m 4 (v 10+16) = work.spent.toNat
  left : readLE m 4 (v 10+20) = work.remaining.toNat

theorem VerifyMachine.keep (data : VerifyMachine domain v m work)
    (same : ∀ i, v 10 ≤ i → i < v 10+360 → a i = m i) : VerifyMachine domain v a work :=
  ⟨data.above, data.room, data.mapped,
    fun zero => data.packed ((read_same _ _ (fun i lo hi => same i (by omega) (by omega))).symm.trans zero),
    (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans data.spent,
    (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans data.left⟩

theorem VerifyCode.charge (code : VerifyCode (loadLinked text 0) policy operand)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+145) w m)
    (frame : Active domain v w pc m)
    (data : VerifyMachine domain v m work)
    (ptr : readLE m 8 (base v+16) = p) (size : readLE m 8 (base v+24) = bs.length)
    (value : SourceOp.Borrow domain m p bs) (clear : SourceOp.MeterClear (v 10) p bs.length) :
    if work.remaining.toNat < VM.units bs.length then Answer text domain s v pc m false
    else Tested text domain s v pc policy (receipt v m (bodyCost work (VM.units bs.length)))
      (ReleaseWords.truth bs) := by
  have machine := frame.machine
  have amount := price value data.room clear
  have next := code.balance (work := work) image hit frame.toFrame machine data.room data.mapped
    data.left size amount
  let r := costRegs rv w bs.length work.remaining.toNat
  have held : Active domain v r pc m := by
    apply frame.keep _ (fun _ _ _ => rfl)
    unfold r costRegs
    iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  split
  · rename_i short
    rw [if_pos short] at next
    exact code.abort layout image next held.toFrame
  rename_i enough
  rw [if_neg enough] at next
  have debit := code.paid (work := work) (n := bs.length) image next machine data.room
    data.mapped data.spent rfl rfl amount (Nat.le_of_not_gt enough)
  let z := receipt v m (bodyCost work (VM.units bs.length))
  have same (i : Nat) (away : i < v 10+16 ∨ v 10+24 ≤ i) : z i = m i := by
    unfold z receipt
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  have := data.above
  have := frame.stack.top
  have kept : Active domain v (chargedRegs rv r work.spent.toNat) pc z := by
    apply held.keep _ (fun i lo hi => same i (by omega))
    unfold chargedRegs
    iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  refine code.test image debit kept data.room data.mapped ?_ rfl ?_
    (value.keep (fun i lo hi => same i (by unfold SourceOp.MeterClear at clear; omega)))
  · rw [read_same _ _ (fun i lo hi => same i (by omega))]
    exact data.packed
  exact (read_same _ _ (fun i lo hi => same i (by omega))).trans ptr

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp
