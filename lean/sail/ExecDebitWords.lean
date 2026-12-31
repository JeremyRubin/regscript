import WalkCharges
import ExecPolicyVerifyCharge

/-! The bank edit and JOIN callers both subtract the charge in x12
  from the balance in x11, then store both 32-bit counters. -/
namespace RegScript.RV64.SailProof

open WalkBatch CSource.Charge

def debitWords (op : Alu) (w : Registers) (spent : Nat) :=
  let t := put (put w 13 (op.signed 32 spent)) 11 (op.subWord (w 11) (w 12))
  put t 12 (op.plus (t 13) (w 12))

theorem debitWords.fields {work : Work} {fee : Nat} (w : Registers)
    (left : w 11 = work.remaining.toNat) (cost : w 12 = fee) (funded : fee ≤ work.remaining.toNat) :
    rv.low (debitWords rv w work.spent.toNat 12) = (bodyCost work fee).spent.toNat ∧
    rv.low (debitWords rv w work.spent.toNat 11) = (bodyCost work fee).remaining.toNat := by
  have fields (op : Alu) : debitWords op w work.spent.toNat 12 =
      op.plus (op.signed 32 work.spent.toNat) (w 12) ∧
      debitWords op w work.spent.toNat 11 = op.subWord (w 11) (w 12) := ⟨rfl, rfl⟩
  rw [(fields rv).1, (fields rv).2, left, cost]
  exact ⟨PolicyOp.addPrice _ (Nat.lt_of_le_of_lt funded work.remaining.toNat_lt),
    sub_units work.remaining funded⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
