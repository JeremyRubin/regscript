import Link.Effects

/-! Read and increment a 32-bit activity counter, with unsigned wraparound. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

def addCounter (m : RAM) (ptr n : Nat) :=
  ((readLE m 4 ptr).toUInt32+n.toUInt32).toNat

theorem addCounter.zero (m : RAM) (ptr : Nat) :
    addCounter m ptr 0 = readLE m 4 ptr := by
  change ((readLE m 4 ptr).toUInt32+0).toNat = _
  rw [UInt32.add_zero, UInt32.toNat_ofNat_of_lt' (read_fits m 4 ptr)]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
