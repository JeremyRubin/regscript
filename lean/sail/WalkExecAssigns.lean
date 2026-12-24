import WalkExecCopyReplay

/-! A prefix of packed MOVEs. Each source reads the file left by the
  preceding writes. Track work separately from the dispatch count. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch

inductive Assigns (width : Nat) : List UInt8 → List UInt8 → (Register → Bytes) → (Register → Bytes) →
    Nat → Nat → Prop
  | done {bs file} : Assigns width bs bs file file 0 0
  | step {b sel : UInt8} {bs tail file final xs price n} :
      b.toNat / 16 = 11 → b.toNat % 16 < 15 → AssignValue width file sel xs →
      Assigns width bs tail (copyFile file b xs) final price n →
      Assigns width (b::0x15::sel::bs) tail file final (1+VM.units xs.length+price) (n+1)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
