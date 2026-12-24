import WalkExecAssignReplay

/-! A prefix of packed literal assignments. Keep the initial and
  final register files explicit so repeated writes compose in order. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch

inductive Assigns : List UInt8 → List UInt8 → (Register → Bytes) → (Register → Bytes) → Nat → Prop
  | done {bs file} : Assigns bs bs file file 0
  | step {b sel : UInt8} {bs tail file final n} :
      b.toNat / 16 = 11 → b.toNat % 16 < 15 → 16 ≤ sel.toNat → sel.toNat < 32 →
      Assigns bs tail (assignFile file b sel) final n →
      Assigns (b::0x15::sel::bs) tail file final (n+1)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
