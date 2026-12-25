import WalkLoopRead

/-! The execution-only cost of a REPEAT body. The first check rejects
  zero bytes before the balance load. A funded debit writes two words. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open CSource.Charge

def units (op : Alu) (n : Nat) := op.right (op.plus n 7) 3

def priced (op : Alu) (w : Registers) (remaining : Nat) :=
  put (put (put w 14 remaining) 15 (op.plus (w 10) 7)) 15 (units op (w 10))

def chargedBody (op : Alu) (w : Registers) (spent : Nat) :=
  let t := put w 17 (op.signed 32 spent)
  let t := put t 14 (op.subWord (w 14) (w 15))
  put t 15 (op.plus (t 17) (w 15))

structure Fee (code : List Insn) (start : Nat) : Prop where
  mode : ∀ op w, runSegment code op 2 (start+368) w =
    let t := put w 14 (op.plus (w 9) 0)
    if w 9 ≠ 0 then .tail (address (start+381)) t else .tail (address (start+370)) t
  zero : ∀ w, runSegment code rv 1 (start+370) w =
    if w 10 = 0 then .tail (address (start+141)) w else .tail (address (start+371)) w
  price : ∀ op w, runSegment code op 4 (start+371) w =
    .read 4 (op.plus (w 8) 20) fun remaining =>
      let t := priced op w remaining
      if t 14 < t 15 then .tail (address (start+141)) t else .tail (address (start+375)) t
  pay : ∀ op w, runSegment code op 6 (start+375) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
      let t := chargedBody op w spent
      .write 4 (op.plus (w 8) 16) (op.low (t 15)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 14)) <|
      .tail (address (start+381)) (put t 14 (op.plus (w 9) 0))

def bodyCost (work : Work) (n : Nat) : Work :=
  ⟨work.spent+n.toUInt32, work.remaining-n.toUInt32⟩

def receipt (v : Registers) (m : RAM) (work : Work) :=
  storeLE (storeLE m 4 (v 10+16) work.spent.toNat) 4 (v 10+20) work.remaining.toNat

theorem units_eq (n : UInt8) : units rv n.toNat = VM.units n.toNat := by
  exact (show ∀ j : Fin 256, units rv j.val = VM.units j.val by decide +kernel) n.toFin

theorem units_bound (n : UInt8) : VM.units n.toNat ≤ 32 := by
  have := n.toNat_lt
  unfold VM.units
  omega

theorem charge (abi : SizeABI) (n : UInt8) (work : Work) :
    chargeRepeat abi n work =
      if n.toNat = 0 ∨ work.remaining.toNat < VM.units n.toNat then some (false, work)
      else some (true, bodyCost work (VM.units n.toNat)) := by
  rw [repeat_eq, VM.CControl.charge_correct]
  by_cases zero : n.toNat = 0
  · simp [zero]
  have small : VM.units n.toNat ≠ 65535 := by have := units_bound n; omega
  simp [zero, show 0 < n.toNat by omega, small, bodyCost]

theorem add_units (x : UInt32) {n : Nat} (small : n ≤ 32) :
    rv.low (rv.plus (rv.signed 32 x.toNat) n) = (x+n.toUInt32).toNat := by
  have := x.toNat_lt
  have cast : n.toUInt32.toNat = n := UInt32.toNat_ofNat_of_lt' (by change n < 2^32; omega)
  simp only [rv, add, sx, UInt32.toNat_add, cast]
  split <;> omega

theorem sub_units (x : UInt32) {n : Nat} (enough : n ≤ x.toNat) :
    rv.low (rv.subWord x.toNat n) = (x-n.toUInt32).toNat := by
  have := x.toNat_lt
  have cast : n.toUInt32.toNat = n := UInt32.toNat_ofNat_of_lt' (by change n < 2^32; omega)
  have le : n.toUInt32 ≤ x := by rwa [UInt32.le_iff_toNat_le, cast]
  simp only [rv, subw, sx, UInt32.toNat_sub_of_le _ _ le, cast]
  split <;> omega

variable {domain : Nat → Prop} {v w t : Registers} {start fuel : Nat} {m : RAM}
  {s : Cpu} {text : List Nat} {work : Work} {calls : UInt32} {n : UInt8}

theorem Fee.remaining (code : Fee (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+371) w m)
    (machine : w 8 = v 10) (size : w 10 = n.toNat) (r : Meter domain v m work calls) :
    Link.AtPC text domain s (fuel+4)
      (if work.remaining.toNat < VM.units n.toNat then start+141 else start+375)
      (priced rv w work.remaining.toNat) m := by
  have := r.room
  apply hit.then_segment image (by decide)
  rw [code.price, machine, show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load r.balance r.remaining ?_
  have fields (op : Alu) : priced op w work.remaining.toNat 14 = work.remaining.toNat ∧
      priced op w work.remaining.toNat 15 = units op (w 10) := ⟨rfl, rfl⟩
  dsimp only
  rw [(fields rv).1, (fields rv).2, size, units_eq]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Fee.funded (code : Fee (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+375) w m)
    (machine : w 8 = v 10) (r : Meter domain v m work calls)
    (balance : w 14 = work.remaining.toNat) (cost : w 15 = VM.units n.toNat)
    (positive : 0 < n.toNat) (enough : VM.units n.toNat ≤ work.remaining.toNat) :
    Link.AtPC text domain s (fuel+6) (start+381)
      (put (chargedBody rv w work.spent.toNat) 14 (rv.plus (w 9) 0))
      (receipt v m (bodyCost work (VM.units n.toNat))) := by
  have nz : work.remaining.toNat ≠ 0 := by unfold VM.units at enough; omega
  obtain ⟨mapped, _, spent, _⟩ := r.funded nz
  have := r.room
  apply hit.then_segment image (k := 6) (by decide)
  rw [code.pay, machine, show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load mapped spent ?_
  have fields (op : Alu) : chargedBody op w work.spent.toNat 15 =
      op.plus (op.signed 32 work.spent.toNat) (w 15) ∧
      chargedBody op w work.spent.toNat 14 = op.subWord (w 14) (w 15) := ⟨rfl, rfl⟩
  dsimp only
  rw [(fields rv).1, (fields rv).2, balance, cost]
  exact Link.Reaches.store (add_units work.spent (units_bound n)) (Link.Reaches.store
    (sub_units work.remaining enough) (Link.Reaches.tail _ _ _ _))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
