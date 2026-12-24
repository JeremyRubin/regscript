import WalkDirectoryRun

/-! Install the descriptor table pointer after reading the routine count.
  Zero rows skip the entire routine loop, including index setup. -/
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

def installed (v : Registers) (m : RAM) := storeLE m 8 (v 2+9728+32) (v 2+24)

def setTable (v r : Registers) (n : Nat) := put (put r 10 n) 9 (v 2+24)

theorem TableArgs.baseAddress (args : TableArgs domain v r) :
    r 20 = v 2+9728 := by
  have := args.state
  have := args.base
  omega

theorem DirectoryLoop.install (loop : DirectoryLoop (loadLinked text 0) site)
    (image : Link.Image text) (args : TableArgs domain v r)
    (hit : Link.AtPC text domain s fuel (site-31) r m)
    (data : TableInput domain v (installed v m) n origin addr bytes d dir) :
    Link.AtPC text domain s (fuel+4) (if n = 0 then site+24 else site-27)
      (setTable v r n) (installed v m) := by
  have count := data.count _ RowChanges.refl
  have before := count.read
  rw [installed, read_disjoint _ _ _ _ _ _ (by omega)] at before
  have := args.stack.room
  have := args.state
  have := data.narrow
  apply hit.then_segment image (by decide)
  rw [loop.setup, args.sp, args.baseAddress,
    show rv.plus (v 2+9728) 0 = v 2+9728 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load count.mapped before ?_
  rw [show rv.signed 32 n = n from if_pos (show n < 2^31 by omega),
    show rv.plus (v 2) 24 = v 2+24 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 2+9728) 32 = v 2+9728+32 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store (show setTable v r n 9 = v 2+24 from rfl) ?_
  change Link.Reaches _ (if n = 0 then Trace.tail (address (site+24)) _
    else .tail (address (site-27)) _) _ _
  split <;> exact Link.Reaches.tail _ _ _ _

theorem setTable.steady : Steady r (setTable v r n) :=
  ((show Steady r r from fun _ _ _ _ _ _ _ _ => rfl).write 10 n (by decide)).write
    9 (v 2+24) (by decide)

theorem DirectoryLoop.beginRows (loop : DirectoryLoop (loadLinked text 0) site)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (site-27) (setTable v r n) a) :
    ∃ w, Link.AtPC text domain s (fuel+4) (site-18) w a ∧ Indexed v r w 0 := by
  have first := hit.then_tail image (by decide) (loop.beginLoop rv (setTable v r n))
  have held : Steady r (setTable v r n) := setTable.steady
  exact ⟨_, first, ⟨((held.write 18 0 (by decide)).write 19 1 (by decide)).write
    21 3 (by decide), rfl, rfl, rfl, rfl⟩⟩

theorem DirectoryLoop.definitions {program : List UInt8} {cost : Nat}
    (loop : DirectoryLoop (loadLinked text 0) site)
    (code : RoutineCode (loadLinked text 0) site start) (scanner : Code text bytes addr start)
    (args : TableArgs domain v r) (data : TableInput domain v (installed v m) n origin addr bytes d dir)
    (hit : Link.AtPC text domain s fuel (site-31) r m)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (count : (dir.starts.2.zip dir.routines).length = n) :
    TableResult text domain s v r (installed v m) site 0 n
      (ReleaseControl.definitionsUsing ReleaseControl.frame dir) := by
  have table := loop.install scanner.headers.image args hit data
  by_cases none : n = 0
  · rw [if_pos none] at table
    have empty := List.length_eq_zero_iff.mp (count.trans none)
    rw [ReleaseControl.definitionsUsing, empty, ReleaseControl.scanDefinitions]
    exact ⟨_, _, _, table, setTable.steady, RowChanges.refl,
      show Recorded v 0 (installed v m) [] by intro j defn found; simp at found⟩
  rw [if_neg none] at table
  obtain ⟨_, first, state⟩ := loop.beginRows scanner.headers.image table
  have entry : headPC site 0 n = site-18 := if_neg (by omega)
  rw [← entry] at first
  exact loop.run code scanner args data first state RowChanges.refl
    (by intro j bad; omega) List.drop_zero (by omega) (ReleaseDirectory.parsed_adjacent parsed)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
