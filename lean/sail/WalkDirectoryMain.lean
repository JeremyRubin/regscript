import WalkDirectoryStart

/-! Recover the main span after the last descriptor and carry the
  recorded summaries through the entire main scan. -/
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

structure MainInput (domain : Nat → Prop) (v : Registers) (m : RAM) (n p addr : Nat)
    (bytes : List Nat) (d : Nat) (dir : ReleaseControl.Directory) : Prop where
  pointer : Cell domain v m 8 (v 2+8) p
  length : Cell domain v m 8 (v 2+16) dir.main.length
  input : ∀ a, RowChanges v 0 n a m → Source domain v p addr bytes dir.main a ∧
    Contents domain v a d p dir none

theorem MainInput.args (main : MainInput domain v m n p addr bytes d dir)
    (args : TableArgs domain v r) (saved : Steady r w)
    (hit : Link.AtPC text domain s fuel site w a) (same : RowChanges v 0 n a m) :
    MainArgs domain v w a p dir.main.length := by
  obtain ⟨_, _, ready, _⟩ := hit
  have h := saved.caller args ready
  have := h.state
  refine ⟨h, saved.base args, ?_, ?_, ?_, ?_⟩
  all_goals rw [h.sp]
  · exact main.pointer.mapped
  · exact main.length.mapped
  · refine (read_same _ _ ?_).trans main.pointer.read
    intro k lo hi
    exact same k (by omega) (by omega) (fun j _ _ => .inl (by unfold row; omega))
  refine (read_same _ _ ?_).trans main.length.read
  intro k lo hi
  exact same k (by omega) (by omega) (fun j _ _ => .inl (by unfold row; omega))

theorem RowChanges.main (previous : RowChanges v 0 n a m) (later : Scratch v z a) :
    RowChanges v 0 n z m :=
  fun k sp rd outputs => (later k sp rd).trans (previous k sp rd outputs)

private theorem countRows (dir : ReleaseControl.Directory) (rows : List (Nat × List UInt8))
    (out : ReleaseControl.scanDefinitions ReleaseControl.summarize
      (fun body => ReleaseControl.scan dir (some body.1) body.2 Extensions.reader) rows = some (.ready defs)) :
    defs.length = rows.length := by
  induction rows generalizing defs with
  | nil => cases out; rfl
  | cons body rest ih =>
    rw [ReleaseControl.scanDefinitions] at out
    cases h : ReleaseControl.scan dir (some body.1) body.2 Extensions.reader <;> rw [h] at out
    · cases out
    · cases out
    dsimp only at out
    obtain ⟨later, full, result⟩ := Option.map_eq_some_iff.mp out
    cases later with
    | success => cases result
    | ready done =>
      cases result
      exact congrArg Nat.succ (ih full)

theorem Recorded.main (args : TableArgs domain v r)
    (full : ReleaseControl.definitionsUsing Extensions.reader dir = some (.ready defs))
    (small : (dir.starts.2.zip dir.routines).length ≤ 255)
    (recorded : Recorded v 0 a defs) (same : Scratch v z a) : Recorded v 0 z defs := by
  intro j defn found
  have bound : j < defs.length := List.getElem?_eq_some_iff.mp found |>.choose
  rw [countRows dir _ full] at bound
  have := args.state
  have old := recorded j defn found
  refine ⟨(read_same _ _ ?_).trans old.repeatCount, (read_same _ _ ?_).trans old.branchCount,
    old.small, old.narrow⟩
  all_goals
    intro k lo hi
    unfold row at lo hi
    exact same k (by omega) (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
