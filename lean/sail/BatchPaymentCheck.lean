import BatchPaymentCode

/-! Read the length and unsigned balance from the argument frame.
  Reject before writing either counter when the full argument cost
  does not fit. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open CSource.Charge

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {l : Site} {pc p n d ptr fuel writePC index : Nat}
  {work : Work} {calls : UInt32}

structure ValueSpan (domain : Nat → Prop) (v : Registers) (m : RAM) (p n : Nat) : Prop where
  stack : Mapped domain 176 (base v)
  pointer : readLE m 8 (base v+48) = p
  length : readLE m 8 (base v+56) = n
  small : n ≤ 520

theorem Active.priced (h : Active domain v pc d w m) (n balance : Nat) :
    Active domain v pc d (pricedArg rv w n balance) m :=
  h.move (((((Fixed.refl w).put 13 n (by decide)).put 10 balance (by decide)).put
    11 _ (by decide)).put 11 _ (by decide))

theorem Payment.check (code : Payment (loadLinked text 0) l writePC) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (l.start+79) w m) (h : Active domain v pc d w m)
    (span : ValueSpan domain v m p n) (meter : Receipt domain v m work calls) :
    Link.AtPC text domain s (fuel+5)
      (if VM.units n ≥ work.remaining.toNat then l.reject else l.start+84)
      (pricedArg rv w n work.remaining.toNat) m := by
  have top := h.frame.top
  rw [h.sp] at top
  have := h.frame.room
  have := meter.budget.fits
  apply hit.then_segment image (k := 5) (by decide)
  rw [code.price, h.sp, h.machine,
    show rv.plus (base v) 56 = base v+56 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => span.stack k (by omega) (by omega)) span.length ?_
  refine Link.Reaches.load meter.budget.mapped meter.remaining ?_
  dsimp only
  have regs (op : Alu) (x y : Nat) :
      pricedArg op w x y 11 = WalkBatch.units op x ∧ pricedArg op w x y 10 = y := ⟨rfl,rfl⟩
  rw [(regs rv n _).1, (regs rv n _).2, argUnits span.small]
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
