import WalkDirectoryAdvance

/-! Scan the suffix of the descriptor table in declaration order.
  The previous row supplies the physical alias path. An early status
  leaves later rows unconstrained. -/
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

theorem DirectoryLoop.run {prior : Option (Nat × List UInt8)}
    (loop : DirectoryLoop (loadLinked text 0) site)
    (code : RoutineCode (loadLinked text 0) site start) (scanner : Code text bytes addr start)
    (args : TableArgs domain v r) (data : TableInput domain v m n origin addr bytes d dir)
    (hit : Link.AtPC text domain s fuel (headPC site i n) w a)
    (state : Indexed v r w i) (same : RowChanges v 0 n a m)
    (prev : Previous domain v a dir origin i prior)
    (suffix : (dir.starts.2.zip dir.routines).drop i = rows)
    (count : i+rows.length = n) (adjacent : ReleaseDirectory.Adjacent prior rows) :
    TableResult text domain s v r a site i n
      (ReleaseControl.scanDefinitions ReleaseControl.summarize
        (fun b => ReleaseControl.scan dir (some b.1) b.2 Extensions.reader) rows) := by
  induction rows generalizing i prior fuel w a with
  | nil =>
    have end_ : i ≥ n := by simp at count; omega
    rw [headPC, if_pos end_] at hit
    exact ⟨_, _, _, hit, state.saved, RowChanges.refl,
      show Recorded v i a [] by intro j defn found; simp at found⟩
  | cons body rest ih =>
    rw [List.length_cons] at count
    have bound : i < n := by omega
    rw [headPC, if_neg (by omega)] at hit
    have found : (dir.starts.2.zip dir.routines)[i]? = some body := by
      have h := congrArg (fun l => l[0]?) suffix
      simpa only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] using h
    have remaining : (dir.starts.2.zip dir.routines).drop (i+1) = rest := by
      rw [← List.drop_drop, suffix]; rfl
    obtain ⟨guard, tail⟩ := adjacent
    have fields := (data.body a same i body found).1
    obtain ⟨cost, t, z, back, keep, change, value⟩ := loop.visit code scanner args hit state
      fields (data.call same bound found) prev guard
    rw [ReleaseControl.scanDefinitions]
    cases parsed : ReleaseControl.scan dir (some body.1) body.2 Extensions.reader with
    | invalid | success =>
      all_goals
        rw [parsed] at back value
        exact ⟨_, _, _, back, keep.saved, RowChanges.refl.prepend change bound, value⟩
    | code instructions =>
      rw [parsed] at back value
      have now := same.visit change bound
      obtain ⟨_, next, current⟩ := loop.nextRow scanner.headers.image args back keep
        (data.count z now) bound data.narrow
      have previous : Previous domain v z dir origin (i+1) (some body) := by
        intro j eq
        cases Nat.succ.inj eq
        exact ⟨body, instructions, rfl, (data.body z now i body found).1, parsed, value⟩
      have done := ih next current now previous remaining (by omega) tail
      exact done.cons (defn := ReleaseControl.summarize instructions) change bound fields.output value

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
