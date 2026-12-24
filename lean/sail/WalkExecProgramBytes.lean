import WalkExecControlBytes
import WalkExecMainRange

/-! Decide a sufficient condition for the public proof from the whole
  decoded program. A directory parse failure, invalid scan or SUCCESS
  cannot reach a main. A short budget can only remove a main path. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch

/-- Strip only the contiguous prefix of literal moves. The classifier
    does not need to construct or evaluate the register file. -/
def afterMoves (main : List UInt8) : List UInt8 :=
  match main with
  | b::0x15::sel::bs =>
    if b.toNat / 16 = 11 ∧ b.toNat % 16 < 15 ∧ 16 ≤ sel.toNat ∧ sel.toNat < 32 then
      afterMoves bs
    else main
  | _ => main

theorem afterMoves.assigns (main : List UInt8) (file : Register → Bytes) :
    ∃ final n, Assigns main (afterMoves main) file final n := by
  unfold afterMoves
  split
  · rename_i b sel bs
    split
    · rename_i ok
      obtain ⟨family, dst, lo, hi⟩ := ok
      obtain ⟨_, _, rest⟩ := afterMoves.assigns bs (assignFile file b sel)
      exact ⟨_, _, .step family dst lo hi rest⟩
    exact ⟨_, _, .done⟩
  exact ⟨_, _, .done⟩

def programBytes (program : List UInt8) : Bool :=
  match programDecision program with
  | .inl _ => true
  | .inr dir =>
    let bs := afterMoves dir.main
    controlBytes bs.length 0 0 bs

theorem programBytes.sound {program : List UInt8} {work : CSource.Charge.Work}
    (checked : programBytes program = true) (dir : ReleaseControl.Directory)
    (live : preflightDecision program work = .inr dir) :
    MainRange dir := by
  unfold preflightDecision at live
  split at live
  · unfold programBytes at checked
    rw [live] at checked
    obtain ⟨_, _, writes⟩ := afterMoves.assigns dir.main (fun _ => [])
    exact ⟨_, _, _, writes, .ofBytes checked⟩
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

-- Overwrite register 14, retaining the intervening assignment to 0.
-- Check both registers in the tail of a main that passes preflight.
example :
    let p : List UInt8 := [0,0xbe,0x15,0x10,0xb0,0x15,0x13,0xbe,0x15,0x11,0x52,14,0x52,0]
    (programDecision p).isRight = true ∧ programBytes p = true := by decide +kernel

example (dir : ReleaseControl.Directory) :
    let verify := fun file => (Tests.sources file (ReleaseInterpreter.initialBanks dir.banks)).verify
    let first := assignFile (fun _ => []) 0xbe 0x10
    let last := assignFile (assignFile first 0xb0 0x13) 0xbe 0x11
    verify first 14 none = none ∧ verify last 14 none = some 1 ∧ verify last 0 none = some 1 :=
  ⟨rfl, rfl, rfl⟩

-- A VERIFY selector may itself equal the MOVE kind byte.
example : programBytes [0,0x52,0x15,0x52,0x11] = true := by decide +kernel

-- This proof excludes MOVE from a register or after a VERIFY.
example : programBytes [0,0xb0,0x15,1] = false := by decide +kernel
example : programBytes [0,0xb0,0x15,0x11,0x52,0,0xbe,0x15,0x1f] = false := by decide +kernel

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
