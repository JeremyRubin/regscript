import WalkRoutineInit

/-! Match the linked routine scanner to the recursive release parser.
  Completed routines expose the exact descriptor summary, including
  empty ranges and frames nested inside either arm of an IF. -/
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

def RoutineResult (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v r : Registers)
    (m : RAM) (slot site : Nat) (parsed : ReleaseControl.Parsed) : Prop :=
  ∃ cost t z, Link.AtPC text domain s cost (routinePC site (ReleaseRange.status parsed.status)) t z ∧
    Restores r t ∧ RoutineChanges v slot z m ∧
    match parsed with
    | .invalid => t 10 = 0
    | .success => t 10 = 2
    | .code body => Peaks slot z (RoutineDepth.bounds (ReleaseControl.traceList ⟨0,0⟩ body))

theorem RoutineCode.preflight (code : RoutineCode (loadLinked text 0) site start)
    (scanner : Code text bytes addr start)
    (hit : Link.AtPC text domain s fuel (site-8) r m)
    (args : RoutineArgs domain v r slot) (input : RoutineInput domain v m slot p addr bytes wire d dir position)
    (pointer : r 10 = p) (len : r 11 = wire.length) :
    RoutineResult text domain s v r m slot site (ReleaseControl.scan dir (some position) wire Extensions.reader) := by
  have first := code.enter scanner.headers.image args hit pointer len
  have out := code.run scanner args input first (Restores.refl _)
    (args.initialState input pointer) _ ((grammar Extensions.reader dir (some position)).classify_part wire)
  rw [root_part Extensions.reader] at out
  obtain ⟨cost, t, z, done, saved, same, summary⟩ := out
  refine ⟨cost, t, z, done, saved, same, ?_⟩
  cases parsed : ReleaseControl.scan dir (some position) wire Extensions.reader with
  | invalid | success => rw [parsed] at summary; exact summary
  | code body =>
    rw [parsed] at summary
    obtain ⟨visits, trace, peaks⟩ := summary
    rw [trace.maxima parsed] at peaks
    exact peaks

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
