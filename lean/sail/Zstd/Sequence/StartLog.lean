import Zstd.Sequence.StartCode
import RegScript.RVZstdLog

/-! Reuse the verifier's byte-sized floor-logarithm proof for the
    specialized spread and population count in compressed_block. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def markerLog (op : Alu) (t : Registers) := byteCount op (bytePairs op (byteSpread op t))

private theorem population (op : Alu) (t : Registers) :
    markerLog op t 14 = RVZstd.log8 op (t 14) := rfl

theorem markerLog.value {t : Registers} (lo : 0 < t 14) (hi : t 14 < 256) :
    markerLog rv t 14 = (t 14).log2 :=
  (population rv t).trans (RVZstd.log8_eq lo hi)

theorem markerLog.keep (op : Alu) (t : Registers) (i : Nat)
    (a : i ≠ 14) (b : i ≠ 16) (c : i ≠ 17) : markerLog op t i = t i := by
  simp only [markerLog, byteCount, bytePairs, byteSpread, put, a, b, c, ↓reduceIte]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
