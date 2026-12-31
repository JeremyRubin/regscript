import WalkRoutineMeasure
import WalkRoutineGuard
import WalkRoutineState

/-! Compose calls, depth observations and loop tests. A successful exit
  carries the actual grammar visits so the same depth theorem applies
  to the C loop and the instruction trace. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.DepthWalk

variable {domain : Nat → Prop} {v w t : Registers} {pc p start d addr : Nat}
  {m a z : RAM} {wire : List UInt8} {st : State} {s : Cpu}
  {dir : ReleaseControl.Directory} {current : Option Nat} {bytes text : List Nat}
variable {site fuel : Nat} {u r : Registers} {result : Wire.PreflightResult}
variable {slot offset here value previous : Nat} {peak : RoutineDepth.Frames}
  {position : Nat}

def routinePC (site : Nat) (result : Wire.PreflightResult) :=
  if result = .complete then site-21 else site+59

def RoutineExit (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (v r : Registers) (m : RAM) (slot site : Nat) (g : Grammar) (wire : List UInt8)
    (st : State) (peak : RoutineDepth.Frames) (result : Wire.PreflightResult) : Prop :=
  ∃ cost t z, Link.AtPC text domain s cost (routinePC site result) t z ∧
    Restores r t ∧ RoutineChanges v slot z m ∧
    match result with
    | .complete => ∃ visits, Visits g wire st visits ∧
        Peaks slot z (RoutineDepth.bounds visits peak)
    | _ => t 10 = statusCode result

variable {next : State} {g : Grammar}

theorem RoutineExit.before (out : RoutineExit text domain s v r m slot site g wire next
    (record peak next) result) (move : g.step wire st = .inr next) :
    RoutineExit text domain s v r m slot site g wire st peak result := by
  obtain ⟨cost, t, z, hit, saved, footprint, measured⟩ := out
  refine ⟨cost, t, z, hit, saved, footprint, ?_⟩
  cases result with
  | complete =>
    obtain ⟨visits, trace, summary⟩ := measured
    exact ⟨_, Visits.next move trace, summary⟩
  | malformed | marker => exact measured

theorem RoutineLoop.advance (code : RoutineLoop (loadLinked text 0) site start)
    (image : Link.Image text) (args : RoutineArgs domain v r slot)
    (old : RoutineState v slot p wire st peak a m) (back : Link.AtPC text domain s fuel (site+7) w z)
    (saved : Restores r w) (change : ScanChanges v z a)
    (more : w 10 = 3) (ok : Valid wire.length next) (state : ScanState v z next) :
    ∃ cost t after, Link.AtPC text domain s cost (if active next then site else site-21) t after ∧
      Restores r t ∧ RoutineState v slot p wire next (record peak next) after m := by
  have branch := code.more w
  have three := (saved 21 (by decide) rfl).trans args.more
  rw [if_neg (show ¬w 10 ≠ w 21 by omega)] at branch
  have hit := back.then_tail image (by decide) branch
  have live := args.measure saved
  obtain ⟨_, u, _, updated, abi, depth, written, peaks⟩ :=
    code.observe image hit live state ok (old.summary.keep args.fields change)
  have newState := old.advance args change state ok written peaks
  obtain ⟨_, t, done, keep⟩ := code.guard image updated (live.kept abi) newState.reader depth
  exact ⟨_, _, _, done, fun i ne quiet =>
    ((abi.trans keep) i quiet).trans (saved i ne quiet), newState⟩

theorem RoutineLoop.run (code : RoutineLoop (loadLinked text 0) site start)
    (scanner : Code text bytes addr start) (args : RoutineArgs domain v r slot)
    (input : RoutineInput domain v m slot p addr bytes wire d dir position)
    (hit : Link.AtPC text domain s fuel (if active st then site else site-21) w a)
    (saved : Restores r w) (old : RoutineState v slot p wire st peak a m)
    (n : Nat) (run : (grammar Extensions.reader dir (some position)).run wire n st = some result) :
    RoutineExit text domain s v r m slot site (grammar Extensions.reader dir (some position)) wire st peak result := by
  induction n generalizing fuel w a st peak with
  | zero => contradiction
  | succ n ih =>
    rw [Grammar.run] at run
    by_cases live : active st
    · rw [if_pos live] at hit
      obtain ⟨mem, data⟩ := old.call input
      obtain ⟨cost, t, z, back, keep, change, effect⟩ :=
        code.returned scanner args.toCallerRegs mem data hit saved
          (fun _ _ _ _ => rfl) old.reader old.valid
      cases move : (grammar Extensions.reader dir (some position)).step wire st with
      | inl status =>
        rw [move] at run effect
        cases Option.some.inj run
        have failed : result ≠ .complete := by
          rintro rfl
          exact live.incomplete _ _ move
        have done := code.stop scanner.headers.image back
          ((keep 19 (by decide) rfl).trans args.one) ((keep 21 (by decide) rfl).trans args.more)
          effect failed
        rw [← show routinePC site result = site+59 from if_neg failed] at done
        refine ⟨_, _, _, done, keep, old.changes.step change, ?_⟩
        cases result <;> first | contradiction | exact effect
      | inr next =>
        rw [move] at run effect
        obtain ⟨more, valid, state⟩ := effect
        obtain ⟨_, _, _, again, same, current⟩ :=
          code.advance scanner.headers.image args old back keep change more valid state
        exact (ih again same current run).before move
    obtain ⟨last, empty⟩ := exhausted old.valid live
    have done := ((grammar Extensions.reader dir (some position)).complete_iff wire st).mpr
      ⟨last, List.isEmpty_iff.mpr empty⟩
    rw [done] at run
    cases Option.some.inj run
    rw [if_neg live] at hit
    exact ⟨_, _, _, hit, saved, old.changes, [], Visits.done last empty, old.summary⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
