import WalkExecFlowBytes
import WalkExecMainRange

/-! Decide a sufficient condition for the public proof from the whole
  decoded program. A directory parse failure, invalid scan or SUCCESS
  cannot reach a main. A short budget can only remove a main path. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch

def programBytes (width : Nat) (program : List UInt8) : Bool :=
  match programDecision program with
  | .inl _ => true
  | .inr dir => flowBytes width dir.main.length 0 0 dir.main

theorem programBytes.sound {width : Nat} {program : List UInt8} {work : CSource.Charge.Work}
    (checked : programBytes width program = true) (dir : ReleaseControl.Directory)
    (live : preflightDecision program work = .inr dir) :
    MainRange width dir := by
  unfold preflightDecision at live
  split at live
  · unfold programBytes at checked
    rw [live] at checked
    exact flowBytes.sound checked (fun _ => Nat.zero_le _)
  contradiction

-- The bytes after an early SUCCESS need no main proof.
example : programDecision [0,0x80,0xb0] = .inl true ∧
    programBytes 1 [0,0x80,0xb0] = true := by decide +kernel

-- A malformed directory is handled by preflight.
example : programDecision [1] = .inl false ∧ programBytes 1 [1] = true := by decide +kernel

-- Verify each ordinal, using literal one on the first visit.
example : programBytes 1 [0,0x50,255,8,0x53,0x30,2,2,0x52,0x30,0x52,0x11] = true := by
  decide +kernel

-- A literal MOVE can be the whole main.
example : programBytes 1 [0,0xb0,0x15,0x11] = true := by decide +kernel

-- Overwrite register 14, retaining the intervening assignment to 0.
-- Check both registers in the tail of a main that passes preflight.
example :
    let p : List UInt8 := [0,0xbe,0x15,0x10,0xb0,0x15,0x13,0xbe,0x15,0x11,0x52,14,0x52,0]
    (programDecision p).isRight = true ∧ programBytes 1 p = true := by decide +kernel

example (dir : ReleaseControl.Directory) :
    let verify := fun file => (Tests.sources file (ReleaseInterpreter.initialBanks dir.banks)).verify
    let first := copyFile (fun _ => []) 0xbe [0]
    let last := copyFile (copyFile first 0xb0 [3]) 0xbe [1]
    verify first 14 none = none ∧ verify last 14 none = some 1 ∧ verify last 0 none = some 1 :=
  ⟨rfl, rfl, rfl⟩

-- A VERIFY selector may itself equal the MOVE kind byte.
example : programBytes 1 [0,0x52,0x15,0x52,0x11] = true := by decide +kernel

-- Copy a literal from register 14 to 0, copy register 0 to itself,
-- then clear 14 from the still empty register 1. VERIFY reads 0.
example :
    let p : List UInt8 := [0,0xbe,0x15,0x11,0xb0,0x15,14,0xb0,0x15,0,0xbe,0x15,1,0x52,0]
    (programDecision p).isRight = true ∧ programBytes 1 p = true := by decide +kernel

-- Four MOVEs cost seven units. VERIFY adds a dispatch and a one-unit read.
example (dir : ReleaseControl.Directory) :
    let first := copyFile (fun _ => []) 0xbe [1]
    let copied := copyFile (copyFile first 0xb0 [1]) 0xb0 [1]
    let last := copyFile copied 0xbe []
    let test := Tests.sources last (ReleaseInterpreter.initialBanks dir.banks)
    Flow 1 (ReleaseInterpreter.initialBanks dir.banks) [] 0 (fun _ => [])
      [0xbe,0x15,0x11,0xb0,0x15,14,0xb0,0x15,0,0xbe,0x15,1,0x52,0] (some ⟨last,9,5⟩) ∧
      test.verify 0 none = some 1 ∧ test.verify 14 none = none := by
  intro first copied last test
  refine ⟨?_, ?_, ?_⟩
  refine .copy (out := some ⟨last,7,4⟩) rfl (by decide) (.literal (by decide) (by decide)) ?_
  refine .copy (xs := [1]) (out := some ⟨last,5,3⟩) rfl (by decide)
    (.register (by decide) rfl (by decide)) ?_
  refine .copy (xs := [1]) (out := some ⟨last,3,2⟩) rfl (by decide)
    (.register (by decide) rfl (by decide)) ?_
  refine .copy (xs := []) (out := some ⟨last,2,1⟩) rfl (by decide)
    (.register (by decide) rfl (by decide)) ?_
  refine .verify (fee := 1) (out := some ⟨last,0,0⟩) rfl ?_
  exact .metered .nil
  · unfold test last copied first; rfl
  · unfold test last; rfl

-- A 256-byte zero source fits exactly at width 256. The following copy
-- reads that entire register before VERIFY rejects its all-zero contents.
example :
    let p : List UInt8 := [0,0xb0,0x15,0x21,0xb1,0x15,0,0x52,1]
    (programDecision p).isRight = true ∧ programBytes 256 p = true ∧
      programBytes 255 p = false := by decide +kernel

-- Interleave MOVEs with VERIFY, including across the boundary of a loop.
example :
    let p : List UInt8 := [0,0xb0,0x15,0x11,0x52,0,0xbe,0x15,0x1f]
    let q : List UInt8 := [0,0x50,1,6,0xb1,0x15,0,0xb0,0x15,0x17,0x52,1]
    (programDecision p).isRight = true ∧ programBytes 1 p = true ∧
    (programDecision q).isRight = true ∧ programBytes 1 q = true := by
  decide +kernel

-- SIZE has the same operand width as MOVE but is outside this proof.
example :
    let p : List UInt8 := [0,0xb0,0x0b,0x11,0x52,0]
    (programDecision p).isRight = true ∧ programBytes 1 p = false := by
  decide +kernel

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
