import WalkExecControlBytes

/-! Decide a sufficient condition for the public proof from the whole
  decoded program. A directory parse failure, invalid scan or SUCCESS
  cannot reach a main. A short budget can only remove a main path. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def programBytes (program : List UInt8) : Bool :=
  match programDecision program with
  | .inl _ => true
  | .inr dir => controlBytes dir.main.length 0 0 dir.main

theorem programBytes.sound {program : List UInt8} {work : CSource.Charge.Work}
    (checked : programBytes program = true) (dir : ReleaseControl.Directory)
    (live : preflightDecision program work = .inr dir) :
    SourceRange (initialTest dir) [] 0 dir.main := by
  unfold preflightDecision at live
  split at live
  · unfold programBytes at checked
    rw [live] at checked
    exact .ofBytes checked
  contradiction

-- The bytes after an early SUCCESS need no main proof.
example : programDecision [0,0x80,0xb0] = .inl true ∧
    programBytes [0,0x80,0xb0] = true := by decide +kernel

-- A malformed directory is handled by preflight.
example : programDecision [1] = .inl false ∧ programBytes [1] = true := by decide +kernel

-- Verify each ordinal, using literal one on the first visit.
example : programBytes [0,0x50,255,8,0x53,0x30,2,2,0x52,0x30,0x52,0x11] = true := by
  decide +kernel

-- A live literal MOVE still requires a register write proof.
example : programBytes [0,0xb0,0x15,0x11] = false := by decide +kernel

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
