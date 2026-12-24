import BatchScan
import Link.Effects
import RegScript.CSourceCharge

/-! The optimized BATCH call inlines debit(m, 1). The zero-budget
branch reaches the rejection tail before reading spent or dispatches.
On the funded branch all three counters use uint32 arithmetic. -/
namespace RegScript.RV64.SailProof.Batch

open CSource.Charge BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def increments (op : Alu) (w : Registers) (spent calls : Nat) :=
  let t := put (put w 11 (op.signed 32 spent)) 12 (op.signed 32 calls)
  let t := put (put t 10 (op.plus (w 10) (2^64-1))) 11 (op.plus (t 11) 1)
  put t 12 (op.plus (t 12) 1)

structure Debit (code : List Insn) (l : Site) : Prop where
  balance : ∀ op w, runSegment code op 2 (l.start+18) w =
    .read 4 (op.plus (w 9) 20) fun n =>
      let t := put w 10 (op.signed 32 n)
      if t 10 = 0 then .tail (address l.reject) t else .tail (address (l.start+20)) t
  funded : ∀ op w, runSegment code op 9 (l.start+20) w =
    .read 4 (op.plus (w 9) 16) fun spent =>
    .read 4 (op.plus (w 9) 24) fun calls =>
      let t := increments op w spent calls
      .write 4 (op.plus (w 9) 16) (op.low (t 11)) <|
      .write 4 (op.plus (w 9) 20) (op.low (t 10)) <|
      .write 4 (op.plus (w 9) 24) (op.low (t 12)) (.tail (address (l.start+34)) t)

structure Receipt (domain : Nat → Prop) (v : Registers) (m : RAM) (work : Work)
    (calls : UInt32) : Prop where
  budget : Field domain v 4 (v 10+20)
  remaining : readLE m 4 (v 10+20) = work.remaining.toNat
  charged : work.remaining.toNat ≠ 0 →
    Field domain v 4 (v 10+16) ∧ Field domain v 4 (v 10+24) ∧
    readLE m 4 (v 10+16) = work.spent.toNat ∧ readLE m 4 (v 10+24) = calls.toNat

def update (v : Registers) (m : RAM) (work : Work) (calls : UInt32) : RAM :=
  let a := storeLE m 4 (v 10+16) work.spent.toNat
  let b := storeLE a 4 (v 10+20) work.remaining.toNat
  storeLE b 4 (v 10+24) calls.toNat

def unitCost (work : Work) : Work := ⟨work.spent+1, work.remaining-1⟩

variable {domain : Nat → Prop} {v w : Registers} {pc d fuel : Nat}
  {text : List Nat} {s : Cpu} {l : Site} {m a : RAM} {work : Work} {calls : UInt32}

theorem Receipt.keep (h : Receipt domain v m work calls)
    (same : ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i) :
    Receipt domain v a work calls := by
  refine ⟨h.budget, (h.budget.read same).trans h.remaining, fun nz => ?_⟩
  obtain ⟨spent, count, r, c⟩ := h.charged nz
  exact ⟨spent, count, (spent.read same).trans r, (count.read same).trans c⟩

private theorem add_one (x : UInt32) :
    rv.low (rv.plus (rv.signed 32 x.toNat) 1) = (x+1).toNat := by
  have := x.toNat_lt
  simp only [rv, add, sx, UInt32.toNat_add, UInt32.toNat_one]
  split <;> omega

private theorem sub_one (x : UInt32) (nz : x.toNat ≠ 0) :
    rv.low (rv.plus (rv.signed 32 x.toNat) (2^64-1)) = (x-1).toNat := by
  have := x.toNat_lt
  have positive : (1 : UInt32) ≤ x := by rw [UInt32.le_iff_toNat_le, UInt32.toNat_one]; omega
  simp only [rv, add, sx, UInt32.toNat_sub_of_le _ _ positive, UInt32.toNat_one]
  split <;> omega

theorem Debit.check (layout : Debit (loadLinked text 0) l) (image : Link.Image text)
    (start : Link.AtPC text domain s fuel (l.start+18) w a)
    (h : Active domain v pc d w a) (r : Receipt domain v a work calls) :
    let t := put w 10 (rv.signed 32 work.remaining.toNat)
    Link.AtPC text domain s (fuel+2)
      (if work.remaining.toNat = 0 then l.reject else l.start+20) t a := by
  apply start.then_segment image (k := 2) (by decide)
  have := r.budget.fits
  rw [layout.balance, h.machine, show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  constructor
  · rw [Link.Backed]
    exact ⟨r.budget.mapped, by dsimp only; split <;> trivial⟩
  · have zero : rv.signed 32 work.remaining.toNat = 0 ↔ work.remaining.toNat = 0 := by
      change sx 32 _ = 0 ↔ _
      unfold sx
      split <;> omega
    rw [Trace.drive, r.remaining]
    dsimp only
    rw [show put w 10 (rv.signed 32 work.remaining.toNat) 10 = rv.signed 32 work.remaining.toNat
      from rfl]
    by_cases z : work.remaining.toNat = 0
    · rw [if_pos z, if_pos (zero.mpr z)]; rfl
    · rw [if_neg z, if_neg (mt zero.mp z)]; rfl

private theorem keep_regs (op : Alu) (w : Registers) (x y : Nat) :
    Fixed w (increments op w x y) ∧ increments op w x y 26 = w 26 :=
  ⟨(((((Fixed.refl w).put 11 _ (by decide)).put 12 _ (by decide)).put 10 _ (by decide)).put
    11 _ (by decide)).put 12 _ (by decide), rfl⟩

private theorem keep_frame (h : Active domain v pc d w a)
    (spent : Field domain v 4 (v 10+16)) (budget : Field domain v 4 (v 10+20))
    (count : Field domain v 4 (v 10+24)) (next : Work) (total : UInt32) :
    Active domain v pc d w (update v a next total) := by
  apply h.store
  intro i inside
  have := h.frame.top
  rw [h.sp] at this
  have := budget.stack
  have := spent.stack
  have := count.stack
  unfold update
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
    store_outside _ _ _ _ _ (by omega)]

private theorem costs (w : Registers) (work : Work) (calls : UInt32)
    (nz : work.remaining.toNat ≠ 0) (loaded : w 10 = rv.signed 32 work.remaining.toNat) :
    let u := increments rv w work.spent.toNat calls.toNat
    rv.low (u 11) = (unitCost work).spent.toNat ∧
    rv.low (u 10) = (unitCost work).remaining.toNat ∧
    rv.low (u 12) = (calls+1).toNat := by
  have regs (op : Alu) (x y : Nat) :
      let u := increments op w x y
      u 11 = op.plus (op.signed 32 x) 1 ∧ u 10 = op.plus (w 10) (2^64-1) ∧
      u 12 = op.plus (op.signed 32 y) 1 := ⟨rfl, rfl, rfl⟩
  obtain ⟨left, mid, right⟩ := regs rv work.spent.toNat calls.toNat
  dsimp only
  rw [left, mid, right, loaded]
  exact ⟨add_one work.spent, sub_one work.remaining nz, add_one calls⟩

private theorem writes (v u : Registers) (after : Work) (total : UInt32)
    (ok : rv.low (u 11) = after.spent.toNat ∧ rv.low (u 10) = after.remaining.toNat ∧
      rv.low (u 12) = total.toNat) :
    Link.Reaches domain
      (.write 4 (v 10+16) (rv.low (u 11)) <|
       .write 4 (v 10+20) (rv.low (u 10)) <|
       .write 4 (v 10+24) (rv.low (u 12)) (.tail pc u)) a ⟨pc, u, update v a after total⟩ := by
  refine Link.Reaches.store ok.1 ?_
  refine Link.Reaches.store ok.2.1 ?_
  refine Link.Reaches.store ok.2.2 ?_
  exact Link.Reaches.tail _ _ _ _

theorem Debit.pay (layout : Debit (loadLinked text 0) l) (image : Link.Image text)
    (start : Link.AtPC text domain s fuel (l.start+20) w a)
    (h : Active domain v pc d w a) (r : Receipt domain v a work calls)
    (nz : work.remaining.toNat ≠ 0) (loaded : w 10 = rv.signed 32 work.remaining.toNat) :
    ∃ u, u 26 = w 26 ∧ Active domain v pc d u (update v a (unitCost work) (calls+1)) ∧
      Link.AtPC text domain s (fuel+9) (l.start+34) u (update v a (unitCost work) (calls+1)) := by
  obtain ⟨spent, count, val, total⟩ := r.charged nz
  let u := increments rv w work.spent.toNat calls.toNat
  obtain ⟨fixed, ptr⟩ := keep_regs rv w work.spent.toNat calls.toNat
  refine ⟨u, ptr, keep_frame (h.move fixed) spent r.budget count _ _, ?_⟩
  apply start.then_segment image (k := 9) (by decide)
  have := count.fits
  rw [layout.funded, h.machine,
    show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 24 = v 10+24 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load spent.mapped val ?_
  refine Link.Reaches.load count.mapped total ?_
  exact writes v u _ _ (costs w work calls nz loaded)

theorem update_values (v : Registers) (m : RAM) (work : Work) (calls : UInt32) :
    let a := update v m work calls
    readLE a 4 (v 10+16) = work.spent.toNat ∧
    readLE a 4 (v 10+20) = work.remaining.toNat ∧
    readLE a 4 (v 10+24) = calls.toNat := by
  dsimp only [update]
  refine ⟨?_, ?_, read_store _ _ _ _ calls.toNat_lt⟩
  · rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ work.spent.toNat_lt
  · rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ work.remaining.toNat_lt

theorem update_outside (v : Registers) (m : RAM) (work : Work) (calls : UInt32) (i : Nat)
    (away : i < v 10+16 ∨ v 10+28 ≤ i) : update v m work calls i = m i := by
  unfold update
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
    store_outside _ _ _ _ _ (by omega)]

/-- The zero case preserves the post-ID RAM. With a positive balance,
the three updated fields agree with the imported debit and the explicit
dispatch increment, including uint32 wraparound. -/
def Debited (text : List Nat) (domain : Nat → Prop) (s : Cpu) (l : Site)
    (v : Registers) (pc d fuel ptr : Nat) (a : RAM) (work : Work) (calls : UInt32) : Prop :=
  if work.remaining.toNat = 0 then
    debit 1 work = some (false, work) ∧
    ∃ t, Preserved v t ∧ t 10 = 0 ∧ Link.AtPC text domain s (fuel+19) pc t a
  else
    debit 1 work = some (true, unitCost work) ∧
    let after := update v a (unitCost work) (calls+1)
    ∃ t, t 26 = ptr ∧ Active domain v pc d t after ∧
      Link.AtPC text domain s (fuel+11) (l.start+34) t after

theorem Debit.run (layout : Debit (loadLinked text 0) l) (image : Link.Image text)
    (ids : Layout (loadLinked text 0) l) (pop : Pop (loadLinked text 0) l)
    (start : Link.AtPC text domain s fuel (l.start+18) w a)
    (h : Active domain v pc d w a) (r : Receipt domain v a work calls) :
    Debited text domain s l v pc d fuel (w 26) a work calls := by
  let u := put w 10 (rv.signed 32 work.remaining.toNat)
  have ready : Active domain v pc d u a := h.move ((Fixed.refl w).put 10 _ (by decide))
  have hit := layout.check image start h r
  dsimp only at hit
  unfold Debited
  split
  · rename_i zero
    rw [if_pos zero] at hit
    exact ⟨by rw [debit_eq, if_pos (by omega)], ready.reject image ids pop hit⟩
  · rename_i nz
    rw [if_neg nz] at hit
    refine ⟨?_, layout.pay (w := u) image hit ready r nz rfl⟩
    rw [debit_eq, if_neg (by omega)]
    rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
