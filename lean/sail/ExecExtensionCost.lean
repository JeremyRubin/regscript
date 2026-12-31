import ExecExtensionSites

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


open WalkBatch CSource.Charge

theorem storedEq {i : Nat} (n dst x : Nat) (eq : a i = m i) :
    storeLE a n dst x i = storeLE m n dst x i := by
  induction n generalizing dst x with
  | zero => exact eq
  | succ n ih => simp only [storeLE,ih]

theorem paidEq {i : Nat} (v : Registers) (charge : Work) (eq : a i = m i) :
    receipt v a charge i = receipt v m charge i :=
  storedEq _ _ _ (storedEq _ _ _ eq)

theorem paidSpan (v : Registers) (charge : Work) (value : SourceOp.Borrow domain a data xs)
    (clear : SourceOp.MeterClear (v 10) data xs.length) :
    SourceOp.Borrow domain (receipt v a charge) data xs := by
  unfold SourceOp.MeterClear at clear
  exact value.keep (fun k lo hi => receipt_outside _ _ _ _ (by omega))

theorem price {fee : Nat} (cost : w 10 = fee) (left : w 11 = work.remaining.toNat)
    (funded : fee ≤ work.remaining.toNat) :
    rv.low (rv.plus (rv.signed 32 work.spent.toNat) (w 10)) = (bodyCost work fee).spent.toNat ∧
      rv.low (rv.subWord (w 11) (w 10)) = (bodyCost work fee).remaining.toNat := by
  rw [cost,left]
  exact ⟨PolicyOp.addPrice _ (Nat.lt_of_le_of_lt funded work.remaining.toNat_lt),
    sub_units work.remaining funded⟩

theorem meter (h : PolicyOp.VerifyMachine domain v m work) :
    rv.plus (v 10) 16 = v 10+16 ∧ rv.plus (v 10) 20 = v 10+20 ∧
    Mapped domain 4 (v 10+16) ∧ Mapped domain 4 (v 10+20) := by
  have := h.room
  exact ⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),
    fun k lo hi => h.mapped k (by omega) (by omega), fun k lo hi => h.mapped k (by omega) (by omega)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp
