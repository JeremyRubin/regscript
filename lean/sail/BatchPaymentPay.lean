import ExecPolicyVerifyPrice
import BatchPaymentCheck

/-! Debit one plus the rounded argument length. LW sign-extends the
  spent counter and LWU zero-extends the balance. Both stores write
  only the low word, including on spent-counter wraparound. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open CSource.Charge

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {l : Site} {pc p n d ptr fuel writePC index : Nat}
  {work : Work} {calls : UInt32}

def valueCost (work : Work) (n : Nat) := WalkBatch.bodyCost work (VM.units n+1)

private theorem paidValues (op : Alu) (w : Registers) (spent p : Nat) :
    let t := paidArg op w spent p
    Fixed w t ∧ t 26 = w 26 ∧ t 22 = w 22 ∧ t 12 = p ∧ t 13 = w 13 ∧
    t 10 = op.subWord (w 10) (op.plus (w 11) 1) ∧
    t 11 = op.plus (op.signed 32 spent) (op.plus (w 11) 1) :=
  ⟨(((((Fixed.refl w).put 14 _ (by decide)).put 11 _ (by decide)).put
    12 _ (by decide)).put 10 _ (by decide)).put 11 _ (by decide),
    rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem costs (small : n ≤ 520) (funded : VM.units n < work.remaining.toNat)
    (balance : w 10 = work.remaining.toNat) (units : w 11 = VM.units n) :
    let t := paidArg rv w work.spent.toNat p
    rv.low (t 11) = (valueCost work n).spent.toNat ∧
    rv.low (t 10) = (valueCost work n).remaining.toNat := by
  obtain ⟨_, _, _, _, _, sub, add⟩ := paidValues rv w work.spent.toNat p
  have amount : VM.units n+1 ≤ 66 := by unfold VM.units; omega
  dsimp only
  rw [add, sub, balance, units, show rv.plus (VM.units n) 1 = VM.units n+1 from
    Nat.mod_eq_of_lt (by omega)]
  exact ⟨PolicyOp.addPrice _ (by omega), WalkBatch.sub_units _ funded⟩

theorem Active.receipt (h : Active domain v pc d w m) (meter : Receipt domain v m work calls)
    (funded : work.remaining.toNat ≠ 0) (next : Work) :
    Active domain v pc d w (WalkBatch.receipt v m next) := by
  have top := h.frame.top
  rw [h.sp] at top
  have := meter.budget.stack
  have := (meter.charged funded).1.stack
  apply h.store
  intro k inside
  unfold WalkBatch.receipt
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

theorem Payment.debitValue (code : Payment (loadLinked text 0) l writePC) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (l.start+84) w m) (h : Active domain v pc d w m)
    (span : ValueSpan domain v m p n) (meter : Receipt domain v m work calls)
    (funded : VM.units n < work.remaining.toNat)
    (balance : w 10 = work.remaining.toNat) (units : w 11 = VM.units n) (length : w 13 = n) :
    let a := WalkBatch.receipt v m (valueCost work n)
    ∃ t, Active domain v pc d t a ∧ t 26 = w 26 ∧ t 22 = w 22 ∧ t 12 = p ∧ t 13 = n ∧
      Link.AtPC text domain s (fuel+7) (l.start+91) t a := by
  obtain ⟨held, desc, reg, ptr, len, _⟩ := paidValues rv w work.spent.toNat p
  have top := h.frame.top
  rw [h.sp] at top
  have := h.frame.room
  have := meter.budget.fits
  obtain ⟨spent, _, value, _⟩ := meter.charged (by omega)
  obtain ⟨add, sub⟩ := costs (p := p) span.small funded balance units
  refine ⟨_, (h.move held).receipt meter (by omega) _, desc, reg, ptr, len.trans length, ?_⟩
  apply hit.then_segment image (k := 7) (by decide)
  rw [code.pay, h.machine, h.sp,
    show rv.plus (base v) 48 = base v+48 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load spent.mapped value ?_
  refine Link.Reaches.load (fun k lo hi => span.stack k (by omega) (by omega)) span.pointer ?_
  refine Link.Reaches.store add ?_
  refine Link.Reaches.store sub ?_
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
