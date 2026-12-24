import WalkExecMeteredCost

/-! The source is an inline literal, a zero byte string that fits the
  cell, the active ordinal, or a register including the destination. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch

inductive AssignValue (width : Nat) (file : Register → Bytes) (ord : Option Nat) (sel : UInt8) : Bytes → Prop
  | literal (lo : 16 ≤ sel.toNat) (hi : sel.toNat < 32) :
      AssignValue width file ord sel [(sel.toNat-16).toUInt8]
  | zero (lo : 32 ≤ sel.toNat) (hi : sel.toNat < 48) (fits : RestrictedC.zeroLength sel.toNat ≤ width) :
      AssignValue width file ord sel (List.replicate (RestrictedC.zeroLength sel.toNat) (0 : UInt8))
  | ordinal {i : Nat} (index : sel.toNat = 48) (active : ord = some i) :
      AssignValue width file ord sel [i.toUInt8]
  | register {xs : Bytes} (src : sel.toNat < 15) (known : file ⟨sel.toNat, src⟩ = xs)
      (fits : xs.length ≤ 520) : AssignValue width file ord sel xs

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
