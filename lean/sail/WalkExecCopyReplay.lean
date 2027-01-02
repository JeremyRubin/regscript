import WalkExecMeteredCost

/-! A register write updates a single cell in the logical file. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch

variable {b sel : UInt8} {xs : Bytes} {file : Register → Bytes}

def copyFile (file : Register → Bytes) (b : UInt8) (value : Bytes) : Register → Bytes :=
  fun r => if r.val = b.toNat % 16 then value else file r

theorem copyFile.self (src : sel.toNat < 15) (known : file ⟨sel.toNat, src⟩ = xs)
    (same : b.toNat % 16 = sel.toNat) : copyFile file b xs = file := by
  funext r
  unfold copyFile
  rw [same]
  split
  · rename_i hit
    rw [show r = ⟨sel.toNat, src⟩ from Fin.ext hit, known]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
