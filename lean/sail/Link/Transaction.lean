import Link.Memory
import SourceBorrow
import RegScript.Extensions.Instructions

/-! The transaction callback returns a borrowed span. Both the selected
bytes and the availability of that span follow from the authenticated
input paths in the transaction context. -/
namespace RegScript.RV64.SailProof.Link

noncomputable section

structure Transaction where
  user : Nat
  target : Nat
  context : Extensions.TxGet.Context

namespace Transaction

open Extensions

/-- Selector 256 is outside the byte range and private to LOADPATH. Direct queries pass index zero.
The linked caller checks the length and pays for every byte it copies. -/
def value (tx : Transaction) (field index : Nat) : Option Bytes := do
  if field = 256 then return (← tx.context.path index).siblings.flatten
  guard (field < 15)
  match ← query field.toUInt8 with
  | .direct f => guard (index = 0); TxGet.select tx.context f
  | .indexed f => TxGet.select tx.context (f index)

theorem path (tx : Transaction) (index : Nat) :
    tx.value 256 index = (tx.context.path index).map fun p => p.siblings.flatten := by
  simp [value, Option.map_eq_bind, Function.comp_def]

theorem unavailable (tx : Transaction) (index : Nat) (missing : tx.context.path index = none) :
    tx.value 256 index = none ∧ tx.value 6 index = none := by
  simp [value, query, TxGet.select, missing, guard]

theorem unknown (tx : Transaction) {field index : Nat} (outside : 14 < field)
    (ordinary : field ≠ 256) :
    tx.value field index = none := by
  simp [value, ordinary, guard, show ¬field < 15 by omega, failure]

/-- Only the output descriptor can change. A failed callback supplies
no value. The caller never consumes the descriptor on that path. -/
def reply (m : RAM) (out ptr : Nat) : Option Bytes → RAM
  | none => m
  | some bs => storeLE (storeLE m 8 out ptr) 8 (out+8) bs.length

theorem keep {m : RAM} {out ptr i : Nat} {bs : Option Bytes}
    (away : i < out ∨ out+16 ≤ i) : reply m out ptr bs i = m i := by
  cases bs with
  | none => rfl
  | some bs =>
    rw [reply, store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

structure Call (tx : Transaction) (domain : Nat → Prop) (w : Registers) (m : RAM)
    (pc field index out ptr : Nat) : Prop where
  link : w 1 = address pc
  user : w 10 = tx.user
  selector : w 11 = field
  operand : w 12 = index
  descriptor : w 13 = out
  room : out+16 ≤ 2^64
  mapped : Mapped domain 16 out
  bytes : ∀ bs, tx.value field index = some bs →
    SourceOp.Borrow domain (reply m out ptr (some bs)) ptr bs

variable {tx : Transaction} {domain : Nat → Prop} {w : Registers} {m : RAM}
  {pc field index out ptr fuel : Nat} {text : List Nat} {s : Cpu}

theorem Call.resume (call : Call tx domain w m pc field index out ptr)
    (hit : AtPC text domain s fuel tx.target w m) :
    ∃ back t, Ready back t (SailProof.ptr pc) ∧
      Covers back (reply m out ptr (tx.value field index)) domain ∧ Restores w t ∧
      t 10 = (tx.value field index).isSome.toNat := by
  obtain ⟨back, t, regs, mem, saved, ok⟩ := hit.hostReturn
    (reply m out ptr (tx.value field index))
    (show (tx.value field index).isSome.toNat < 2^64 by
      cases (tx.value field index).isSome <;> decide)
  rw [call.link] at regs
  exact ⟨_, _, regs, mem, saved, ok⟩

end Transaction

/-- Apart from the transaction callback, the two arms use the linked
instructions and the same memory routines as the rest of the verifier. -/
inductive ThroughTransaction (text : List Nat) (domain : Nat → Prop) (tx : Transaction)
    (post : Cpu → Prop) : Cpu → Prop where
  | memory {s} : ThroughMemory text domain post s → ThroughTransaction text domain tx post s
  | call {s fuel w m pc field index out p} : AtPC text domain s fuel tx.target w m →
      tx.Call domain w m pc field index out p →
      (∀ back t, Ready back t (ptr pc) →
        Covers back (Transaction.reply m out p (tx.value field index)) domain →
        Restores w t → t 10 = (tx.value field index).isSome.toNat →
        ThroughMemory text domain post back) → ThroughTransaction text domain tx post s

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
