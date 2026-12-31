import WalkDirectoryMain

/-! Compose the checked descriptor loop with the main scan, preserving
  the distinct early outcomes and the summary table used by execution. -/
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

def classification (dir : ReleaseControl.Directory) : Wire.PreflightResult :=
  match ReleaseControl.definitionsUsing Extensions.reader dir with
  | none => .malformed
  | some .success => .marker
  | some (.ready _) => ReleaseRange.status (ReleaseControl.scan dir none dir.main Extensions.reader).status

def Scanned (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v r : Registers)
    (m : RAM) (site n : Nat) (dir : ReleaseControl.Directory) : Prop :=
  ∃ cost t z, Link.AtPC text domain s cost (exitPC (site+33) (classification dir)) t z ∧
    Steady r t ∧ RowChanges v 0 n z (installed v m) ∧ t 10 = statusCode (classification dir) ∧
    ∀ defs, ReleaseControl.definitionsUsing Extensions.reader dir = some (.ready defs) →
      Recorded v 0 z defs

theorem DirectoryLoop.preflight {program : List UInt8} {cost : Nat}
    (loop : DirectoryLoop (loadLinked text 0) site)
    (routines : RoutineCode (loadLinked text 0) site start)
    (main : Main (loadLinked text 0) (site+33) start)
    (scanner : Code text bytes addr start)
    (hit : Link.AtPC text domain s fuel (site-31) r m)
    (args : TableArgs domain v r) (data : TableInput domain v (installed v m) n origin addr bytes d dir)
    (input : MainInput domain v (installed v m) n p addr bytes d dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (count : (dir.starts.2.zip dir.routines).length = n) :
    Scanned text domain s v r m site n dir := by
  obtain ⟨f, t, a, done, saved, changes, out⟩ :=
    loop.definitions routines scanner args data hit parsed count
  unfold Scanned classification
  cases read : ReleaseControl.definitionsUsing Extensions.reader dir with
  | none =>
    rw [read] at done out
    exact ⟨_, _, _, done, saved, changes, out, by intro defs bad; cases bad⟩
  | some result =>
    rw [read] at done out
    cases result with
    | success =>
      exact ⟨_, _, _, done, saved, changes, out, by intro defs bad; cases bad⟩
    | ready defs =>
      obtain ⟨src, directory⟩ := input.input a changes
      have caller := input.args args saved done changes
      obtain ⟨cost, u, z, back, keep, same, value⟩ :=
        main.preflight scanner done caller src directory
      have narrow : (dir.starts.2.zip dir.routines).length ≤ 255 := count.symm ▸ data.narrow
      refine ⟨_, _, _, back, (saved.write 9 3 (by decide)).after keep, changes.main same,
        value, ?_⟩
      intro summaries eq
      cases eq
      exact Recorded.main args read narrow out same

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
