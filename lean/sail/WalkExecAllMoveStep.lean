import WalkExecAllCells

/-! Reading a scanned argument preserves the scope. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {activation : Activation} {k : Scope} {pos : Nat} {b : UInt8} {rest : Bytes}

theorem Scope.readByte {dir : ReleaseControl.Directory} {program : Bytes}
    (head : (k.reader activation dir pos (b::rest)).rest program = b::rest) :
    (k.reader activation dir pos (b::rest)).afterId program = k.reader activation dir (pos+1) rest ∧
      (k.reader activation dir (pos+1) rest).rest program = rest := by
  have eq : (k.reader activation dir pos (b::rest)).afterId program = k.reader activation dir (pos+1) rest := by
    rw [Suspended.afterId, head]
    simp [Scope.reader]
    omega
  exact ⟨eq, by rw [← eq]; exact Suspended.rest_after head⟩

theorem Scope.readArgs {dir : ReleaseControl.Directory} {program args : Bytes}
    (h : (k.reader activation dir pos (args ++ rest)).rest program = args ++ rest) :
    (k.reader activation dir (pos+args.length) rest).rest program = rest := by
  induction args generalizing pos with
  | nil => exact h
  | cons b args ih =>
    have next := ih (pos := pos+1) (Scope.readByte h).2
    rw [List.length_cons, show pos+(args.length+1) = pos+1+args.length by omega]
    exact next

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
