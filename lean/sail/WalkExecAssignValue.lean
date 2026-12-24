import WalkExecAssignReplay

/-! The source is either an inline literal or the current resident
  register, including the destination itself. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch

inductive AssignValue (file : Register → Bytes) (sel : UInt8) : Bytes → Prop
  | literal (lo : 16 ≤ sel.toNat) (hi : sel.toNat < 32) :
      AssignValue file sel [(sel.toNat-16).toUInt8]
  | register {xs : Bytes} (src : sel.toNat < 15) (known : file ⟨sel.toNat, src⟩ = xs)
      (fits : xs.length ≤ 520) : AssignValue file sel xs

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
