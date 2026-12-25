import WalkDirectoryMemory

/-! Advance to the next descriptor or to main preflight. A marker or
  invalid result takes the common status path and needs no summary
  for the unscanned suffix. -/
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

def headPC (site i n : Nat) := if i ≥ n then site+24 else site-18

theorem DirectoryLoop.nextRow (loop : DirectoryLoop (loadLinked text 0) site)
    (image : Link.Image text) (args : TableArgs domain v r)
    (hit : Link.AtPC text domain s fuel (site-21) w a) (state : Indexed v r w i)
    (count : Cell domain v a 4 (v 2+9728) n) (bound : i < n) (small : n ≤ 255) :
    ∃ t, Link.AtPC text domain s (fuel+3) (headPC site (i+1) n) t a ∧
      Indexed v r t (i+1) := by
  have := args.state
  have := state.saved.base args
  have := count.fits
  have loc : w 20 = v 2+9728 := by omega
  refine ⟨put (put w 10 n) 18 (i+1), ?_,
    ⟨(state.saved.write 10 n (by decide)).write 18 (i+1) (by decide),
      state.table, rfl, state.one, state.more⟩⟩
  apply hit.then_segment image (by decide)
  rw [loop.advance, loc,
    show rv.plus (v 2+9728) 0 = v 2+9728 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load count.mapped count.read ?_
  rw [state.index, show rv.plus i 1 = i+1 from Nat.mod_eq_of_lt (by omega)]
  change Link.Reaches _ (if i+1 ≥ n then Trace.tail (address (site+24)) _
    else .tail (address (site-18)) _) _ _
  unfold headPC
  split <;> exact Link.Reaches.tail _ _ _ _

def afterRows (site : Nat) : Option ReleaseControl.Definitions → Nat
  | some (.ready _) => site+24
  | _ => site+59

def TableResult (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v r : Registers)
    (m : RAM) (site i n : Nat) (out : Option ReleaseControl.Definitions) : Prop :=
  ∃ cost t z, Link.AtPC text domain s cost (afterRows site out) t z ∧
    Steady r t ∧ RowChanges v i n z m ∧
    match out with
    | none => t 10 = 0
    | some .success => t 10 = 2
    | some (.ready defs) => Recorded v i z defs

theorem TableResult.cons {defn : ReleaseControl.Routine} {out : Option ReleaseControl.Definitions}
    (result : TableResult text domain s v r a site (i+1) n out)
    (same : RoutineChanges v (row v i) a m) (bound : i < n)
    (region : Region domain v 8 (row v i+16))
    (summary : Peaks (row v i) a defn.peak) :
    TableResult text domain s v r m site i n (out.map (ReleaseControl.Definitions.prepend defn)) := by
  obtain ⟨cost, t, z, hit, saved, later, values⟩ := result
  have change := later.prepend same bound
  cases out with
  | none => exact ⟨_, _, _, hit, saved, change, values⟩
  | some out =>
    cases out with
    | success => exact ⟨_, _, _, hit, saved, change, values⟩
    | ready defs =>
      exact ⟨_, _, _, hit, saved, change,
        Recorded.cons (defn := defn) (later.keepPeak region summary) values⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
