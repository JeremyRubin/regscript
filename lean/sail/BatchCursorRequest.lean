import ExecBankCursor
import BatchCursor

/-! The executing batch supplies real bank and age outputs to rs_cursor. -/
namespace RegScript.RV64.SailProof.Batch.Cursor

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {l : Site}
  {v w t u : Registers} {pc d c count fuel selector n table len id prev pos : Nat}
  {m a : RAM} {answer : Option Nat}

structure Request (domain : Nat → Prop) (v : Registers) (m : RAM)
    (d selector table len id prev count : Nat) : Prop where
  fits : ∀ i, v i < 2^64
  room : 64 ≤ base v
  scratch : Mapped domain 64 (base v-64)
  space : BankOp.Cursor.Space domain (base v) d (base v+44) (base v+32)
    (BankOp.Cursor.position table selector)
  fields : Bindings domain v d len m
  valid : selector ≠ 0 ∧ selector ≤ 2*len
  binding : readLE m 1 (d+(selector-1)/2+1592) = id
  bank : id < 64
  pointer : readLE m 8 (d+1568) = table
  previous : readLE m 4 (BankOp.Cursor.position table selector) = prev
  live : readLE m 4 (d+24 * id+12) = count

def Returned (text : List Nat) (domain : Nat → Prop) (s : Cpu) (l : Site)
    (v w : Registers) (pc d id pos : Nat) (m : RAM) (answer : Option Nat) :=
  ∃ a, (∀ i, i < base v-64 ∨ v 2 ≤ i → a i = BankOp.Cursor.update m pos answer i) ∧
    match answer with
    | none => ∃ t f, Preserved v t ∧ t 10 = 0 ∧ Link.AtPC text domain s f pc t a
    | some value => ∃ t f, Active domain v pc d t a ∧ t 22 = w 22 ∧ t 26 = w 26 ∧
        readLE a 4 (base v+44) = id ∧ readLE a 8 (base v+32) = value ∧
        Link.AtPC text domain s f (l.start+62) t a

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch.Cursor
