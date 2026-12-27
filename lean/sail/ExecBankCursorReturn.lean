import ExecBankCursorWords
import ExecBankCursorState
import SourceRingIndex

/-! Validate the computed age against the bank count, update exactly its
  cursor slot and transfer the age to the common bank dispatch. -/
namespace RegScript.RV64.SailProof.BankOp.Cursor

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w u t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start word pc fuel p len id op pool selector n : Nat}
  {bs tail rest : Bytes}
variable {pos value : Nat} {answer : Option Nat}

variable {prev size table count : Nat}

structure Request (domain : Nat → Prop) (v : Registers) (m : RAM)
    (pool selector table size id prev count : Nat) : Prop where
  room : pool+1847 ≤ 2^64
  poolSpace : Mapped domain 1847 pool
  fits : position table selector+4 ≤ 2^64
  ageSpace : Mapped domain 4 (position table selector)
  apart : position table selector+4 ≤ BankOp.base v ∨ v 2 ≤ position table selector
  machine : v 10+352 ≤ 2^64
  mapped : Mapped domain 8 (v 10+344)
  deques : readLE m 8 (v 10+344) = pool
  valid : selector ≠ 0 ∧ selector ≤ 2*size
  small : size ≤ 255
  cursorCount : readLE m 4 (pool+1552) = size
  binding : readLE m 1 (pool+(selector-1)/2+1592) = id
  bank : id < 64
  pointer : readLE m 8 (pool+1568) = table
  previous : readLE m 4 (position table selector) = prev
  live : readLE m 4 (pool+24 * id+12) = count

theorem Request.location (req : Request domain v m pool selector table size id prev count)
    (index : w 11 = (selector-1)/2) :
    rv.plus (rv.plus table (rv.left (w 11) 2)) 0 = position table selector := by
  have := req.fits
  rw [index]
  simp only [position, rv, add, slli, Nat.shiftLeft_eq] at *
  omega

structure Selected (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (id op pool selector : Nat) : Prop extends Pending domain v w pc m id op pool where
  ptr : w 10 = pool
  slot : w 11 = (selector-1)/2
  bound : w 12 = id

def Returned (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start id op pool pos : Nat) (m : RAM) (answer : Option Nat) :=
  match answer with
  | none => PolicyOp.Answer text domain s v pc m false
  | some value =>
    let a := storeLE m 4 pos value
    ∃ w k, Aged domain v w pc a id op pool value ∧
      Link.AtPC text domain s k (if op = 0 then start+248 else start+37) w a

private theorem CallCode.commit (code : CallCode (loadLinked text 0) start word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+339) w m)
    (ready : Selected domain v w pc m id op pool selector)
    (req : Request domain v m pool selector table size id prev count)
    (age : w 9 = value) (fits : value < 2^32) :
    Returned text domain s v pc start id op pool (position table selector) m (some value) := by
  have := req.room
  have := req.apart
  have := req.bank
  let p := position table selector
  let a := storeLE m 4 p value
  let r := put (put w 10 table) 11 (rv.left (w 11) 2)
  let t := put r 10 (rv.plus table (r 11))
  let u := Age.resume rv t
  have step : Link.AtPC text domain s (fuel+8) (start+347) u a := by
    apply hit.then_segment image (by decide)
    rw [code.write, ready.ptr, show rv.plus pool 1568 = pool+1568 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => req.poolSpace i (by omega) (by omega)) req.pointer ?_
    change Link.Reaches _ (.write 4 (rv.plus (t 10) 0) (rv.low (w 9))
      (if u 20 ≠ u 12 then _ else _)) _ _
    have ptr : t 10 = rv.plus table (rv.left (w 11) 2) := rfl
    have same : u 20 = u 12 := ready.bank.trans ready.bound.symm
    rw [ptr,req.location ready.slot,age,if_neg (fun h => h same)]
    exact Link.Reaches.store (show rv.low value = value from Nat.mod_eq_of_lt fits) (.tail _ _ _ _)
  have aged : Aged domain v u pc a id op pool value := by
    refine ⟨?_, ?_, ?_, ?_, ready.index, ready.deques, age⟩
    · unfold u Age.resume t r
      iterate 6 refine BankOp.Frame.put ?_ _ _ (by decide)
      exact ready.toFrame.keep (fun _ _ => rfl) (fun i lo hi => store_outside _ _ _ _ _ (by omega))
    · change rv.plus (w 22) 0 = _
      rw [ready.machine]
      exact Nat.mod_eq_of_lt (ready.stack.fits 10)
    · change rv.plus (w 21) 0 = _
      rw [ready.dst]
      exact Nat.mod_eq_of_lt (ready.stack.fits 13)
    change rv.plus (w 20) 0 = _
    rw [ready.bank]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨u, _, aged, aged.branch code.branch image
    (step.then_tail image (by decide) (code.finish u))⟩

theorem CallCode.bounded (code : CallCode (loadLinked text 0) start word)
    (layout : BankOp.Layout (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+333) w m)
    (ready : Selected domain v w pc m id op pool selector)
    (req : Request domain v m pool selector table size id prev count) (age : w 9 = value) :
    Returned text domain s v pc start id op pool (position table selector) m
      (if value < count then some value else none) := by
  have := req.room
  have := req.bank
  let t := put (rowRegs rv w) 13 count
  have frame : Pending domain v t pc m id op pool := by
    unfold t rowRegs
    iterate 5 refine Pending.put ?_ _ _ (by decide)
    exact ready.toPending
  have step : Link.AtPC text domain s (fuel+6)
      (if value ≥ count then start+71 else start+339) t m := by
    apply hit.then_segment image (by decide)
    rw [code.limit]
    have addr (alu : Alu) : rowRegs alu w 14 = alu.plus (w 10)
        (alu.minus (alu.left (w 12) 5) (alu.left (w 12) 3)) := rfl
    dsimp only
    rw [addr,ready.bound,ready.ptr,SourceOp.rowOffset req.bank (by omega),
      show rv.plus (pool+24 * id) 12 = pool+24 * id+12 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => req.poolSpace i (by omega) (by omega)) req.live ?_
    change Link.Reaches _ (if t 9 ≥ t 13 then _ else _) _ _
    rw [show t 9 = value from age, show t 13 = count from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  split
  · rename_i lt
    rw [if_neg (Nat.not_le_of_lt lt)] at step
    have : count < 2^32 := by rw [← req.live]; exact read_fits m 4 _
    exact code.commit image step ⟨frame,ready.ptr,ready.slot,ready.bound⟩ req age (by omega)
  rw [if_pos (by omega : value ≥ count)] at step
  exact frame.toFrame.abort layout image step

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Cursor
