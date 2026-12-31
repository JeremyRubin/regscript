import WalkDirectorySelect
import RegScript.DirectorySpans

/-! A new pointer invokes the scanner. On a repeated pointer the parsed
  directory relates both bodies, so the previous summary suffices.
  The descriptor's own signature is unchanged. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v w t u r : Registers} {site start fuel slot d p addr origin : Nat}
  {m a z : RAM} {wire : List UInt8} {s : Cpu}
  {dir : ReleaseControl.Directory} {bytes text : List Nat}
  {i j n position : Nat} {peak : RoutineDepth.Frames} {body : Nat × List UInt8}
  {rows : List (Nat × List UInt8)} {defs : List ReleaseControl.Routine}

def Previous (domain : Nat → Prop) (v : Registers) (m : RAM) (dir : ReleaseControl.Directory)
    (origin i : Nat) (prior : Option (Nat × List UInt8)) : Prop :=
  ∀ j, i = j+1 → ∃ body code, prior = some body ∧ Row domain v m j origin body ∧
    ReleaseControl.scan dir (some body.1) body.2 Extensions.reader = .code code ∧
    Peaks (row v j) m (ReleaseControl.summarize code).peak

def RowResult (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v r : Registers)
    (m : RAM) (site i : Nat) (parsed : ReleaseControl.Parsed) : Prop :=
  ∃ cost t z, Link.AtPC text domain s cost (routinePC site (ReleaseRange.status parsed.status)) t z ∧
    Indexed v r t i ∧ RoutineChanges v (row v i) z m ∧
    match parsed with
    | .invalid => t 10 = 0
    | .success => t 10 = 2
    | .code code => Peaks (row v i) z (ReleaseControl.summarize code).peak

theorem DirectoryLoop.fresh (loop : DirectoryLoop (loadLinked text 0) site)
    (code : RoutineCode (loadLinked text 0) site start) (scanner : Code text bytes addr start)
    (args : TableArgs domain v r) (fields : Row domain v m i origin body)
    (input : RoutineInput domain v m (row v i) (origin+body.1) addr bytes body.2 d dir body.1)
    (read : ReadRow text domain s v r m site i (origin+body.1)) :
    RowResult text domain s v r m site i (ReleaseControl.scan dir (some body.1) body.2 Extensions.reader) := by
  obtain ⟨_, _, hit, state, dest, pointer, len⟩ :=
    loop.loadLength scanner.headers.image read fields
  obtain ⟨cost, t, z, done, same, changes, summary⟩ := code.preflight scanner hit
    (state.routine args hit dest fields.output) input pointer len
  refine ⟨cost, t, z, done, state.after same, changes, ?_⟩
  cases parsed : ReleaseControl.scan dir (some body.1) body.2 Extensions.reader <;>
    rw [parsed] at summary <;> exact summary

theorem DirectoryLoop.visit {prior : Option (Nat × List UInt8)}
    (loop : DirectoryLoop (loadLinked text 0) site)
    (code : RoutineCode (loadLinked text 0) site start) (scanner : Code text bytes addr start)
    (args : TableArgs domain v r) (hit : Link.AtPC text domain s fuel (site-18) w m)
    (state : Indexed v r w i) (fields : Row domain v m i origin body)
    (input : RoutineInput domain v m (row v i) (origin+body.1) addr bytes body.2 d dir body.1)
    (previous : Previous domain v m dir origin i prior)
    (adjacent : ∀ a, prior = some a → a.1 = body.1 → a = body) :
    RowResult text domain s v r m site i (ReleaseControl.scan dir (some body.1) body.2 Extensions.reader) := by
  have image := scanner.headers.image
  cases i with
  | zero =>
    exact loop.fresh code scanner args fields input (loop.firstRow image args hit state fields)
  | succ i =>
    obtain ⟨before, instructions, prev, old, parsed, summary⟩ := previous i rfl
    rcases loop.laterRow image hit state old fields with fresh | ⟨equal, _, _, copy, live, slot⟩
    · exact loop.fresh code scanner args fields input fresh
    have alias := adjacent before prev equal
    rw [alias] at parsed
    have dest := fields.output
    rw [row_succ] at dest slot
    obtain ⟨_, _, done, saved, change, peak⟩ :=
      loop.inheritPeak image copy slot old.output dest summary
    rw [parsed]
    rw [← row_succ] at change peak
    exact ⟨_, _, _, done, live.preserve saved, fun i _ _ h => change i h, peak⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
