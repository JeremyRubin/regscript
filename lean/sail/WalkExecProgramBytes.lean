import WalkExecControlBytes
import WalkExecMainRange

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
  | .inr dir =>
    controlBytes dir.main.length 0 0 dir.main ||
      match dir.main with
      | b::0x15::sel::bs =>
        decide (b.toNat / 16 = 11 ∧ b.toNat % 16 < 15 ∧ 16 ≤ sel.toNat ∧ sel.toNat < 32) &&
          controlBytes bs.length 0 0 bs
      | _ => false

theorem programBytes.sound {program : List UInt8} {work : CSource.Charge.Work}
    (checked : programBytes program = true) (dir : ReleaseControl.Directory)
    (live : preflightDecision program work = .inr dir) :
    MainRange dir := by
  unfold preflightDecision at live
  split at live
  · unfold programBytes at checked
    rw [live] at checked
    rcases Bool.or_eq_true_iff.mp checked with source | move
    · exact .sources (.ofBytes source)
    split at move
    · rename_i b sel bs head
      simp only [Bool.and_eq_true, decide_eq_true_eq] at move
      obtain ⟨⟨family, dst, lo, hi⟩, tail⟩ := move
      exact .assign head family dst lo hi (.ofBytes tail)
    contradiction
  contradiction

-- The bytes after an early SUCCESS need no main proof.
example : programDecision [0,0x80,0xb0] = .inl true ∧
    programBytes [0,0x80,0xb0] = true := by decide +kernel

-- A malformed directory is handled by preflight.
example : programDecision [1] = .inl false ∧ programBytes [1] = true := by decide +kernel

-- Verify each ordinal, using literal one on the first visit.
example : programBytes [0,0x50,255,8,0x53,0x30,2,2,0x52,0x30,0x52,0x11] = true := by
  decide +kernel

-- A literal MOVE can be the whole main.
example : programBytes [0,0xb0,0x15,0x11] = true := by decide +kernel

-- MOVE literal one into register 14, then VERIFY that register.
example : (programDecision [0,0xbe,0x15,0x11,0x52,14]).isRight = true ∧
    programBytes [0,0xbe,0x15,0x11,0x52,14] = true := by decide +kernel

example (dir : ReleaseControl.Directory) :
    (initialTest dir).verify 14 none = none ∧
    (assignTest dir 0xbe 0x11).verify 14 none = some 1 := ⟨rfl, rfl⟩

-- Register sources and a second assignment fall outside this proof.
example : programBytes [0,0xb0,0x15,1] = false := by decide +kernel
example : programBytes [0,0xb0,0x15,0x11,0xbe,0x15,0x1f] = false := by decide +kernel

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
