import ExecExtensionWords
import Link.Transaction
import ExecDebitWords

/-! The RV table stores the opaque user pointer at offset zero. The page
tracker at +72 precedes the borrowed transaction callback at +80. -/
namespace RegScript.RV64.SailProof.ExtensionOp

noncomputable section

open Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

variable {tx : Link.Transaction} {table pcNext fail machine field index src dst data : Nat}
  {post : Cpu → Prop} {work : CSource.Charge.Work}


structure Table (text : List Nat) (domain : Nat → Prop) (tx : Link.Transaction)
    (machine table : Nat) (m : RAM) : Prop where
  pointer : readLE m 8 (machine+8) = table
  room : table+88 ≤ 2^64
  mapped : Mapped domain 88 table
  user : readLE m 8 table = tx.user
  callback : readLE m 8 (table+80) = address tx.target
  external : (loadLinked text 0).length ≤ tx.target

theorem Table.keep (h : Table text domain tx machine table m)
    (header : ∀ i, machine+8 ≤ i → i < machine+16 → a i = m i)
    (same : ∀ i, table ≤ i → i < table+88 → a i = m i) :
    Table text domain tx machine table a :=
  ⟨(read_same _ _ header).trans h.pointer,h.room,h.mapped,
    (read_same _ _ (fun i lo hi => same i lo (by omega))).trans h.user,
    (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans h.callback,h.external⟩

theorem Table.addresses (h : Table text domain tx machine table m) :
    rv.plus table 80 = table+80 ∧ rv.plus table 0 = table ∧
    Mapped domain 8 (table+80) ∧ Mapped domain 8 table ∧
    address tx.target ≠ 0 ∧ address tx.target < 2^64 := by
  have := h.room
  exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    fun i lo hi => h.mapped i (by omega) (by omega), fun i lo hi => h.mapped i lo (by omega),
    by unfold address origin; omega, h.callback ▸ read_fits _ _ _⟩

def response (tx : Link.Transaction) (field index data out : Nat) (m : RAM) :=
  Link.Transaction.reply m out data (tx.value field index)

theorem response.keep {i out : Nat} (away : i < out ∨ out+16 ≤ i) :
    response tx field index data out m i = m i :=
  Link.Transaction.keep away

structure Returned (domain : Nat → Prop) (a : RAM) (out data : Nat) (bs : Bytes) : Prop where
  ptr : readLE a 8 out = data
  size : readLE a 8 (out+8) = bs.length
  value : SourceOp.Borrow domain a data bs

structure Storage (domain : Nat → Prop) (machine lo hi data : Nat) (m : RAM)
    (value : Option Bytes) : Prop where
  span : ∀ bs, value = some bs → SourceOp.Borrow domain m data bs
  separate : ∀ bs, value = some bs → data+bs.length ≤ lo ∨ hi ≤ data
  meter : ∀ bs, value = some bs → SourceOp.MeterClear machine data bs.length

theorem Storage.keep {lo hi : Nat} (h : Storage domain machine lo hi data m value)
    (same : ∀ i, i < lo ∨ hi ≤ i → a i = m i) :
    Storage domain machine lo hi data a value := by
  refine { h with span := ?_ }
  intro bs eq
  have := h.separate bs eq
  exact (h.span bs eq).keep (fun i lower upper => same i (by omega))

theorem Storage.returned {lo hi out : Nat}
    (h : Storage domain machine lo hi data m (tx.value field index))
    (low : lo ≤ out) (high : out+16 ≤ hi) (found : tx.value field index = some bs) :
    Returned domain (response tx field index data out m) out data bs := by
  have input := h.span bs found
  have := input.room
  have := h.separate bs found
  refine ⟨?_,?_,input.keep (fun i lower upper => response.keep (by omega))⟩
  · unfold response
    rw [found,Link.Transaction.reply,read_disjoint _ 8 (out+8) _ 8 out (by omega)]
    exact read_store _ _ _ _ (by change data < 2^64; omega)
  unfold response
  rw [found,Link.Transaction.reply]
  exact read_store _ _ _ _ (by change bs.length < 2^64; omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp
