import ExecPolicyVerifyPrice

/-! Machine fields available to the policy handlers. -/
namespace RegScript.RV64.SailProof.PolicyOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel source operand addr p len : Nat}
  {sel : UInt8} {bs : List UInt8}

open WalkBatch CSource.Charge

variable {work : Work} {n : Nat}

structure VerifyMachine (domain : Nat → Prop) (v : Registers) (m : RAM) (work : Work) : Prop where
  above : v 2 ≤ v 10
  room : v 10+352 ≤ 2^64
  mapped : Mapped domain 352 (v 10)
  packed : readLE m 8 (v 10+344) ≠ 0
  spent : readLE m 4 (v 10+16) = work.spent.toNat
  left : readLE m 4 (v 10+20) = work.remaining.toNat

theorem VerifyMachine.keep (data : VerifyMachine domain v m work)
    (same : ∀ i, v 10 ≤ i → i < v 10+352 → a i = m i) : VerifyMachine domain v a work :=
  ⟨data.above, data.room, data.mapped,
    fun zero => data.packed ((read_same _ _ (fun i lo hi => same i (by omega) (by omega))).symm.trans zero),
    (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans data.spent,
    (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans data.left⟩


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp
