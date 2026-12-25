import ExecReductionPopcount

/-! Factor the Hamming step through the single byte of differing bits.
  The kernel checks the three mask stages on all 256 possible bytes. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private theorem counts : ∀ a b : Fin 16,
    let n := 16*a.val + b.val
    count rv n = ((List.range 8).filter fun i => n.testBit i).length := by decide +kernel

private theorem count_byte (n : Nat) (byte : n < 256) :
    count rv n = ((List.range 8).filter fun i => n.testBit i).length := by
  have eq := counts ⟨n / 16, by omega⟩ ⟨n % 16, by omega⟩
  dsimp only at eq
  rw [show 16*(n/16)+n%16 = n by omega] at eq
  exact eq

theorem pop_eq (x y : UInt8) : pop rv x.toNat y.toNat =
    ((List.range 8).filter fun i => (x.toNat ^^^ y.toNat).testBit i).length := by
  change count rv (y.toNat ^^^ x.toNat) = _
  rw [Nat.xor_comm]
  exact count_byte _ (Nat.xor_lt_two_pow (n := 8) x.toNat_lt y.toNat_lt)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
