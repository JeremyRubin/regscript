import BatchPaymentPay

/-! Transfer a paid argument to the linked rs_write_value entry.
  Keep the argument index, descriptor and saved visitor frame in
  the same state as the actual write arguments. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open CSource.Charge

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {l : Site} {pc p n d ptr fuel writePC index : Nat}
  {work : Work} {calls : UInt32}

structure AtWrite (text : List Nat) (domain : Nat → Prop) (s : Cpu) (l : Site) (writePC : Nat)
    (v : Registers) (pc d index ptr p n : Nat) (m : RAM) (t : Registers) : Prop where
  hit : ∃ fuel, Link.AtPC text domain s fuel writePC t m
  active : Active domain v pc d t m
  link : t 1 = address (l.start+95)
  machine : t 10 = v 10
  register : t 11 = index
  pointer : t 12 = p
  length : t 13 = n
  next : t 22 = index
  descriptor : t 26 = ptr

private theorem writeValues (op : Alu) (w : Registers) (ret : Nat) :
    let t := put (writeArgs op w) 1 ret
    Fixed w t ∧ t 10 = op.plus (w 9) 0 ∧ t 11 = op.plus (w 22) 0 ∧
      t 12 = w 12 ∧ t 13 = w 13 ∧ t 22 = w 22 ∧ t 26 = w 26 :=
  ⟨(((Fixed.refl w).put 10 _ (by decide)).put 11 _ (by decide)).put 1 _ (by decide),
    rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Payment.invoke (code : Payment (loadLinked text 0) l writePC) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (l.start+91) w m) (h : Active domain v pc d w m)
    (room : v 10 < 2^64) (small : w 22 < 2^64) :
    ∃ t, AtWrite text domain s l writePC v pc d (w 22) (w 26) (w 12) (w 13) m t := by
  obtain ⟨keep, machine, reg, ptr, len, index, desc⟩ := writeValues rv w (address (l.start+95))
  refine ⟨_, ⟨fuel+4, ?_⟩, h.move keep, rfl, machine.trans ?_,
    reg.trans (Nat.mod_eq_of_lt small), ptr, len, index, desc⟩
  · apply hit.then_tail image (by decide)
    rw [code.setup, Replay.direct_call code.target]
  rw [h.machine]
  exact Nat.mod_eq_of_lt room

def PaymentResult (text : List Nat) (domain : Nat → Prop) (s : Cpu) (l : Site) (writePC : Nat)
    (v : Registers) (pc d index ptr p n : Nat) (m : RAM) (work : Work) :=
  if VM.units n ≥ work.remaining.toNat then
    (∀ abi, debit (1 + spanUnits abi n 8) work = some (false, work)) ∧
      CallResult text domain s v pc m false
  else
    (∀ abi, debit (1 + spanUnits abi n 8) work = some (true, valueCost work n)) ∧
      ∃ t, AtWrite text domain s l writePC v pc d index ptr p n
        (WalkBatch.receipt v m (valueCost work n)) t

theorem Payment.run (code : Payment (loadLinked text 0) l writePC) (image : Link.Image text)
    (ids : Layout (loadLinked text 0) l) (pop : Pop (loadLinked text 0) l)
    (hit : Link.AtPC text domain s fuel (l.start+79) w m) (h : Active domain v pc d w m)
    (span : ValueSpan domain v m p n) (meter : Receipt domain v m work calls) (small : w 22 < 2^64) :
    PaymentResult text domain s l writePC v pc d (w 22) (w 26) p n m work := by
  have check := code.check image hit h span meter
  have active := h.priced n work.remaining.toNat
  unfold PaymentResult
  split
  · rename_i empty
    rw [if_pos empty] at check
    obtain ⟨_, held, zero, back⟩ := active.reject image ids pop check
    exact ⟨fun abi => (argCost span.small abi).trans (if_pos empty), _, _, held, zero, back⟩
  rename_i enough
  rw [if_neg enough] at check
  obtain ⟨t, live, desc, reg, ptr, len, next⟩ :=
    code.debitValue image check active span meter (Nat.lt_of_not_ge enough) rfl (argUnits span.small) rfl
  have := meter.budget.fits
  have same : t 22 = w 22 := reg
  have result := code.invoke image next live (by omega) (by rw [same]; exact small)
  rw [same, desc, ptr, len] at result
  exact ⟨fun abi => (argCost span.small abi).trans (if_neg enough), result⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
