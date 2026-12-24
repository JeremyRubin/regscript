import WalkFrame
import BatchDebit

/-! The outer execution debit is shared by packed and ordinary
headers. A zero balance skips both counter reads and all stores. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open CSource.Charge

def charged (op : Alu) (w : Registers) (spent calls : Nat) :=
  let t := put (put w 28 (op.signed 32 spent)) 29 (op.signed 32 calls)
  let t := put (put t 10 (op.plus (w 10) (2^64-1))) 28 (op.plus (t 28) 1)
  put t 29 (op.plus (t 29) 1)

structure Debit (code : List Insn) (start : Nat) : Prop where
  check : ∀ op w, runSegment code op 2 (start+53) w =
    .read 4 (op.plus (w 18) 20) fun balance =>
      let t := put w 10 (op.signed 32 balance)
      if t 10 = 0 then .tail (address (start+161)) t else .tail (address (start+55)) t
  pay : ∀ op w, runSegment code op 8 (start+55) w =
    .read 4 (op.plus (w 18) 16) fun spent =>
    .read 4 (op.plus (w 18) 24) fun calls =>
      let t := charged op w spent calls
      .write 4 (op.plus (w 18) 16) (op.low (t 28)) <|
      .write 4 (op.plus (w 18) 20) (op.low (t 10)) <|
      .write 4 (op.plus (w 18) 24) (op.low (t 29)) (.tail (address (start+63)) t)

structure Meter (domain : Nat → Prop) (v : Registers) (m : RAM)
    (work : Work) (calls : UInt32) : Prop where
  room : v 10+28 ≤ 2^64
  balance : Mapped domain 4 (v 10+20)
  remaining : readLE m 4 (v 10+20) = work.remaining.toNat
  funded : work.remaining.toNat ≠ 0 → Mapped domain 4 (v 10+16) ∧ Mapped domain 4 (v 10+24) ∧
    readLE m 4 (v 10+16) = work.spent.toNat ∧ readLE m 4 (v 10+24) = calls.toNat

variable {domain : Nat → Prop} {v w : Registers} {pc p len start d fuel : Nat}
  {m : RAM} {s : Cpu} {text : List Nat} {work : Work} {calls : UInt32}
  {b : UInt8} {bs : List UInt8}

def balance (w : Registers) (work : Work) :=
  put w 10 (rv.signed 32 work.remaining.toNat)

theorem Debit.test (layout : Debit (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+53) w m)
    (arg : w 18 = v 10) (r : Meter domain v m work calls) :
    Link.AtPC text domain s (fuel+2) (if work.remaining.toNat = 0 then start+161 else start+55)
      (balance w work) m := by
  apply hit.then_segment image (by decide)
  rw [layout.check, arg, show rv.plus (v 10) 20 = v 10+20 from
    Nat.mod_eq_of_lt (by have := r.room; omega)]
  refine Link.Reaches.load r.balance r.remaining ?_
  have zero : rv.signed 32 work.remaining.toNat = 0 ↔ work.remaining.toNat = 0 := by
    change sx 32 _ = 0 ↔ _
    unfold sx
    split <;> omega
  dsimp only
  rw [show put w 10 (rv.signed 32 work.remaining.toNat) 10 = rv.signed 32 work.remaining.toNat
    from rfl]
  simp only [zero]
  split <;> exact Link.Reaches.tail _ _ _ _

def paid (w : Registers) (work : Work) (calls : UInt32) :=
  charged rv (balance w work) work.spent.toNat calls.toNat

theorem Debit.funded (layout : Debit (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+55) (balance w work) m)
    (arg : w 18 = v 10) (r : Meter domain v m work calls) (nz : work.remaining.toNat ≠ 0) :
    Link.AtPC text domain s (fuel+8) (start+63) (paid w work calls)
      (Batch.update v m (Batch.unitCost work) (calls+1)) := by
  obtain ⟨spent, dispatches, cost, count⟩ := r.funded nz
  have values (op : Alu) (t : Registers) :
      let u := charged op t work.spent.toNat calls.toNat
      u 28 = op.plus (op.signed 32 work.spent.toNat) 1 ∧
      u 10 = op.plus (t 10) (2^64-1) ∧ u 29 = op.plus (op.signed 32 calls.toNat) 1 :=
    ⟨rfl, rfl, rfl⟩
  have eq := values rv (balance w work)
  have := r.room
  apply hit.then_segment image (by decide)
  rw [layout.pay, show balance w work 18 = v 10 from arg,
    show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 24 = v 10+24 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load spent cost ?_
  refine Link.Reaches.load dispatches count ?_
  dsimp only at eq ⊢
  rw [eq.1, eq.2.1, eq.2.2,
    show balance w work 10 = rv.signed 32 work.remaining.toNat from rfl]
  exact Link.Reaches.store (Batch.add_one work.spent) (Link.Reaches.store
    (Batch.sub_one work.remaining nz) (Link.Reaches.store (Batch.add_one calls)
      (Link.Reaches.tail _ _ _ _)))

def Charged (text : List Nat) (domain : Nat → Prop) (s : Cpu) (start pc fuel : Nat)
    (v w : Registers) (m : RAM) (work : Work) (calls : UInt32) : Prop :=
  if work.remaining.toNat = 0 then
    debit 1 work = some (false, work) ∧
    ∃ t, Preserved v t ∧ t 10 = 0 ∧ Link.AtPC text domain s (fuel+9) pc t m
  else
    debit 1 work = some (true, Batch.unitCost work) ∧
    Link.AtPC text domain s (fuel+10) (start+63) (paid w work calls)
      (Batch.update v m (Batch.unitCost work) (calls+1))

theorem Debit.run (layout : Debit (loadLinked text 0) start) (image : Link.Image text)
    (pop : Link.Epilogue (loadLinked text 0) (start+161) 80 slots)
    (hit : Link.AtPC text domain s fuel (start+53) w m)
    (frame : Frame domain v pc w m) (arg : w 18 = v 10) (r : Meter domain v m work calls) :
    Charged text domain s start pc fuel v w m work calls := by
  have check := layout.test image hit arg r
  unfold Charged
  split
  · rename_i zero
    rw [if_pos zero] at check
    have kept : Restores w (balance w work) := by
      intro i _ quiet
      exact if_neg (by rintro rfl; contradiction)
    obtain ⟨t, abi, value, back⟩ := frame.finish pop image check kept (fun _ _ _ => rfl)
    have result : balance w work 10 = 0 := by
      change rv.signed 32 work.remaining.toNat = 0
      rw [zero]; rfl
    exact ⟨by rw [debit_eq, if_pos (by omega)], t, abi, value.trans result, back⟩
  · rename_i nz
    rw [if_neg nz] at check
    refine ⟨?_, layout.funded image check arg r nz⟩
    rw [debit_eq, if_neg (by omega)]
    rfl

theorem Debit.packed (layout : Debit (loadLinked text 0) start) (image : Link.Image text)
    (push : Entry (loadLinked text 0) start)
    (pop : Link.Epilogue (loadLinked text 0) (start+161) 80 slots)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m (b::bs))
    (bound : v 10+360 ≤ 2^64) (field : Mapped domain 8 (v 10+352))
    (pointer : readLE (consumed v len b bs m) 8 (v 10+352) = d) (pool : d ≠ 0)
    (exec : v 11 = 0) (meter : Meter domain v (consumed v len b bs m) work calls) :
    Charged text domain s start pc 20 v (fetched v p len d b bs)
      (consumed v len b bs m) work calls := by
  have begin_ := push.enter image entry ram h input
  have read := push.readHeader image begin_ h input bound field pointer
  rw [if_neg pool] at read
  have hit := push.mode image read
  have flag : fetched v p len d b bs 11 = 0 := exec
  rw [if_neg (fun ne => ne flag)] at hit
  exact layout.run image pop hit (h.frame (Restores.refl _)) rfl meter

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
