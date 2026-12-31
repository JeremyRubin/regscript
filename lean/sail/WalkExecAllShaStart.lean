import ExecStreamChargeCode

/-! Account for one eight-byte length per expanded descriptor in framed mode. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

theorem streamSeed (n len : Nat) (framed : Bool) (bound : n ≤ 64) (size : 40 ≤ len ∧ len ≤ 103) :
    rv.plus (rv.plus len (rv.mask (rv.minus 0 framed.toNat) (rv.left n 3))) (2^64-40) =
      len-40+(if framed then 8*n else 0) := by
  have mask : rv.mask (rv.minus 0 framed.toNat) (rv.left n 3) = (if framed then 8*n else 0) := by
    cases framed
    · exact (show ∀ i : Fin 65, rv.mask 0 (rv.left i.val 3) = 0 by decide +kernel) ⟨n,by omega⟩
    exact (show ∀ i : Fin 65, rv.mask (2^64-1) (rv.left i.val 3) = 8 * i.val by
      decide +kernel) ⟨n,by omega⟩
  rw [mask]
  have small : len + (if framed then 8*n else 0) < 2^64 := by split <;> omega
  simp only [rv, add, Nat.mod_eq_of_lt small]
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
