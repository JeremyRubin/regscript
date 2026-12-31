import RegScript.CSourceReleaseScan

namespace RegScript.CSource.ReleaseScan
open Wire Driver

/-- These are the only prefixes that reach a frame-entry depth test.
A reserved destination or an earlier success marker still takes priority. -/
private def blocked (s : Step.State μ) : Bytes → Bool
  | 0x50 :: _ => decide (s.loops.toNat ≥ HeaderControl.loop.limit)
  | 0x53 :: _ => decide ((s.depth - s.loops).toNat ≥ HeaderControl.branch.limit)
  | _ => false

private theorem repeat_full (d : ReleaseControl.Directory) (definition : Option Nat)
    (s : Step.State μ) (full : s.loops.toNat ≥ HeaderControl.loop.limit) (tail : Bytes) :
    ScanEngine.transition s (ReleaseRange.physical ReleaseControl.frame d definition s.loops.toNat 0x50 tail) =
      some (.invalid,s) := by
  have step : ReleaseControl.frame d definition s.loops.toNat 0x50 tail =
      (do return .ordinary (← Wire.frame 0x50 tail)) := by rfl
  rw [ReleaseRange.physical,step]
  cases tail with
  | nil => rfl
  | cons last more =>
    cases more with
    | nil => rfl
    | cons len bytes =>
      cases found : span len.toNat bytes <;>
        simp [Wire.frame,found,ScanEngine.transition,ReleaseControl.Frame.physical,full]

private theorem branch_full (d : ReleaseControl.Directory) (definition : Option Nat)
    (s : Step.State μ) (full : (s.depth - s.loops).toNat ≥ HeaderControl.branch.limit) (tail : Bytes) :
    ScanEngine.transition s (ReleaseRange.physical ReleaseControl.frame d definition s.loops.toNat 0x53 tail) =
      some (.invalid,s) := by
  have step : ReleaseControl.frame d definition s.loops.toNat 0x53 tail =
      (do return .ordinary (← ReleaseControl.branch tail)) := by
    cases definition <;> rfl
  rw [ReleaseRange.physical,step]
  cases tail with
  | nil => rfl
  | cons selector sizes =>
    cases parsed : ReleaseControl.branch (selector :: sizes) with
    | none => rfl
    | some f =>
      change (do
        let (t, rest) ← VM.readCompact sizes
        let (n, bodies) ← VM.readCompact rest
        let (yes, next) ← span t bodies
        let (no, tail) ← span n next
        return Frame.branch selector (2 + compactWidth t + compactWidth n) yes no tail) = some f at parsed
      simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at parsed
      obtain ⟨⟨t,rest⟩,_,⟨n,bodies⟩,_,⟨yes,next⟩,_,⟨no,tail⟩,_,rfl⟩ := parsed
      simp [ScanEngine.transition,ReleaseControl.Frame.physical,full]

/-- A guard-first observation of the header. The operand reader is
called only after a frame has passed its depth check. -/
def checkedHeader (d : ReleaseControl.Directory) (definition : Option Nat) (mem : Bytes)
    (s : Step.State μ) : Option (Status × Step.State μ) :=
  let r := ScanEngine.window s
  if blocked s (r.unread mem) then some (.invalid,s)
  else ScanEngine.transition s (read d definition s.loops.toNat mem r)

/-- The release scanner may decode immutable operands before checking
depth. Even truncated or noncanonical lengths have the same terminal
observation. The local reader on rejection is discarded. -/
theorem checkedHeader_eq (d : ReleaseControl.Directory) (definition : Option Nat) (mem : Bytes)
    (s : Step.State μ) {max : Nat} (live : (ScanEngine.window s).Live mem max) (narrow : max < 2^32)
    (mode : Step.Mode) :
    checkedHeader d definition mem s = ScanEngine.header (decoder d definition) mem mode s := by
  unfold checkedHeader ScanEngine.header
  dsimp only [decoder,standard]
  split
  · rename_i full
    rw [read_eq d definition _ live narrow]
    generalize (ScanEngine.window s).unread mem = bytes at full ⊢
    unfold blocked at full
    split at full
    · exact (repeat_full d definition s (of_decide_eq_true full) _).symm
    · exact (branch_full d definition s (of_decide_eq_true full) _).symm
    · contradiction
  · rfl

/-- Substitute the early check into an actual header step. The walk
invariant supplies the physical cursor bounds. The result includes
the walker's translation of COMPLETE to WALK_MORE. -/
theorem checkedStep_eq (d : ReleaseControl.Directory) (definition : Option Nat)
    {mem : Bytes} {c : Step.State μ} {s : Native.Scan.State}
    (rep : ScanStack.Rep c s) (safe : Native.Scan.Valid mem.length s)
    (size : mem.length ≤ 4000000) (inside : c.pos ≠ c.limit) :
    Step.call ⟨true⟩ (Step.withSourceRepeat (fun _ => checkedHeader d definition mem)) c =
      ScanEngine.step (decoder d definition) mem c := by
  rw [ScanEngine.step,Step.call_header _ _ _ inside,Step.call_header _ _ _ inside]
  dsimp only [Step.withSourceRepeat]
  rw [checkedHeader_eq d definition mem c (ScanEngine.cursor_le mem rep safe size)
    (by decide) ⟨true⟩]

end RegScript.CSource.ReleaseScan
