import WalkCharges
import WalkLoopRead

/-! The execution-only cost of a REPEAT body. The first check rejects
  zero bytes before the balance load. A funded debit writes two words. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open CSource.Charge

def priced (op : Alu) (w : Registers) (remaining : Nat) :=
  put (put (put w 15 remaining) 16 (op.plus (w 11) 7)) 16 (units op (w 11))

def chargedBody (op : Alu) (w : Registers) (spent : Nat) :=
  let t := put w 17 (op.signed 32 spent)
  let t := put t 15 (op.subWord (w 15) (w 16))
  put t 16 (op.plus (t 17) (w 16))

structure Fee (code : List Insn) (start : Nat) : Prop where
  mode : ∀ op w, runSegment code op 3 (start+108) w =
    let t := put (put w 10 (op.plus (w 18) 0)) 13 (op.plus (w 9) 0)
    if w 9 ≠ 0 then .tail (address (start+121)) t else .tail (address (start+111)) t
  zero : ∀ w, runSegment code rv 1 (start+111) w =
    if w 11 = 0 then .tail (address (start+63)) w else .tail (address (start+112)) w
  price : ∀ op w, runSegment code op 4 (start+112) w =
    .read 4 (op.plus (w 10) 20) fun remaining =>
      let t := priced op w remaining
      if t 15 < t 16 then .tail (address (start+63)) t else .tail (address (start+116)) t
  pay : ∀ op w, runSegment code op 5 (start+116) w =
    .read 4 (op.plus (w 10) 16) fun spent =>
      let t := chargedBody op w spent
      .write 4 (op.plus (w 10) 16) (op.low (t 16)) <|
      .write 4 (op.plus (w 10) 20) (op.low (t 15)) <|
      .tail (address (start+121)) t

theorem charge (abi : SizeABI) (n : UInt8) (work : Work) :
    chargeRepeat abi n work =
      if n.toNat = 0 ∨ work.remaining.toNat < VM.units n.toNat then some (false, work)
      else some (true, bodyCost work (VM.units n.toNat)) := by
  rw [repeat_eq, VM.CControl.charge_correct]
  by_cases zero : n.toNat = 0
  · simp [zero]
  have small : VM.units n.toNat ≠ 65535 := by have := units_bound n; omega
  simp [zero, show 0 < n.toNat by omega, small, bodyCost]

variable {domain : Nat → Prop} {v w t : Registers} {start fuel : Nat} {m : RAM}
  {s : Cpu} {text : List Nat} {work : Work} {calls : UInt32} {n : UInt8}

theorem Fee.remaining (code : Fee (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+112) w m)
    (machine : w 10 = v 10) (size : w 11 = n.toNat) (r : Meter domain v m work calls) :
    Link.AtPC text domain s (fuel+4)
      (if work.remaining.toNat < VM.units n.toNat then start+63 else start+116)
      (priced rv w work.remaining.toNat) m := by
  have := r.room
  apply hit.then_segment image (by decide)
  rw [code.price, machine, show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load r.balance r.remaining ?_
  have fields (op : Alu) : priced op w work.remaining.toNat 15 = work.remaining.toNat ∧
      priced op w work.remaining.toNat 16 = units op (w 11) := ⟨rfl, rfl⟩
  dsimp only
  rw [(fields rv).1, (fields rv).2, size, units_eq]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Fee.funded (code : Fee (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+116) w m)
    (machine : w 10 = v 10) (r : Meter domain v m work calls)
    (balance : w 15 = work.remaining.toNat) (cost : w 16 = VM.units n.toNat)
    (positive : 0 < n.toNat) (enough : VM.units n.toNat ≤ work.remaining.toNat) :
    Link.AtPC text domain s (fuel+5) (start+121)
      (chargedBody rv w work.spent.toNat)
      (receipt v m (bodyCost work (VM.units n.toNat))) := by
  have nz : work.remaining.toNat ≠ 0 := by unfold VM.units at enough; omega
  obtain ⟨mapped, _, spent, _⟩ := r.funded nz
  have := r.room
  apply hit.then_segment image (k := 5) (by decide)
  rw [code.pay, machine, show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load mapped spent ?_
  have fields (op : Alu) : chargedBody op w work.spent.toNat 16 =
      op.plus (op.signed 32 work.spent.toNat) (w 16) ∧
      chargedBody op w work.spent.toNat 15 = op.subWord (w 15) (w 16) := ⟨rfl, rfl⟩
  dsimp only
  rw [(fields rv).1, (fields rv).2, balance, cost]
  exact Link.Reaches.store (add_units work.spent (units_bound n)) (Link.Reaches.store
    (sub_units work.remaining enough) (Link.Reaches.tail _ _ _ _))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
