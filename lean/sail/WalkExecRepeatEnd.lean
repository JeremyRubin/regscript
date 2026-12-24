import WalkExecEndStep
import WalkExecRepeatSlice

/-! The saved visit count includes the current iteration. On zero
  remaining visits the walker restores the enclosing ordinal. On a
  rewind it increments the active byte and returns to the body start. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v w caller : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {site pc addr start owner count reader : Nat}
  {program bs : List UInt8} {work : Work} {calls : UInt32}
  {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
  {x : Prefix} {n len : Nat} {ord : UInt8}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {f : Suspended}
variable {l : Site}
variable {j left pos width parent value : Nat} {b : RAM} {t : Cpu}
  {next : List Saved} {outer : List Nat}
variable {origin : Nat}

def repeatFrame (cur : Suspended) (x : Prefix) (ids : List Nat) (left : Nat) : Saved :=
  ⟨cur.len, x.stop cur.len, ids.headD 0, x.width.toNat, left+1⟩

def Suspended.bodyEnd (cur : Suspended) (x : Prefix) : Suspended :=
  {cur.repeatBody x with pos := x.stop cur.len}

theorem EndAt.decrement
    (atEnd : EndAt domain t v w m site start owner origin (cur.bodyEnd x)
      (repeatFrame cur x ids left :: frames) (ord.toNat::ids))
    (code : Continuations text start) :
    ∃ u, Loop w (x.stop cur.len) frames.length ids.length u ∧
      Link.AtPC text domain t 28 (if left = 0 then start+148 else start+28)
        u (counted w frames.length left m) := by
  obtain ⟨slot, _⟩ := atEnd.state.frames
  exact code.count.enter code.toRanges atEnd.ready atEnd.ram atEnd.abi atEnd.input
    atEnd.stack atEnd.small atEnd.state.depth slot.count atEnd.bound atEnd.state.loops

theorem EndAt.leave
    (atEnd : EndAt domain t v w m site start owner origin (cur.bodyEnd x)
      (repeatFrame cur x ids 0 :: frames) (ord.toNat::ids))
    (code : Continuations text start) :
    EndBack text domain t v w m site (cur.repeatTail x) frames (ord.toNat::ids) ids := by
  obtain ⟨u, regs, hit⟩ := atEnd.decrement code
  rw [if_pos rfl] at hit
  obtain ⟨slot, _⟩ := atEnd.state.frames
  have small : frames.length < 36 := atEnd.small
  have bound : ids.length < 4 := atEnd.bound
  have back := code.count.last code.toRanges atEnd.abi atEnd.stack small bound regs hit
    slot.range (fun _ => ⟨atEnd.machine, slot.outer⟩)
  dsimp only [afterLast] at back
  rw [if_neg (fun ne => ne atEnd.call.execute)] at back
  refine ⟨_, EndWrites.leave atEnd.low atEnd.args atEnd.call small, back,
    atEnd.state.popRepeat atEnd.stack atEnd.abi atEnd.machine small bound, ?_, ?_, ?_⟩
  · have := atEnd.machine.state
    dsimp only [restoreRange, outerState]
    iterate 3 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (slot.outer ▸ read_fits m 1 _)
  · intro ne
    have := atEnd.machine.state
    dsimp only [restoreRange, outerState]
    iterate 4 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    rw [if_neg (mt List.length_eq_zero_iff.mp ne)]
    exact read_store _ _ _ _ (by decide)
  intro _ empty
  have := atEnd.machine.state
  dsimp only [restoreRange, outerState]
  iterate 4 rw [read_disjoint _ _ _ _ _ _ (by omega)]
  rw [if_pos (List.length_eq_zero_iff.mpr empty)]
  exact read_store _ _ _ _ (by decide)

theorem EndAt.rewind
    (atEnd : EndAt domain t v w m site start owner origin (cur.bodyEnd x)
      (repeatFrame cur x ids (left+1) :: frames) (ord.toNat::ids))
    (code : Continuations text start) :
    EndBack text domain t v w m site (cur.repeatBody x)
      (repeatFrame cur x ids left :: frames) (ord.toNat::ids) ((ord+1).toNat::ids) := by
  obtain ⟨u, regs, hit⟩ := atEnd.decrement code
  rw [if_neg (Nat.succ_ne_zero _)] at hit
  obtain ⟨slot, _⟩ := atEnd.state.frames
  obtain ⟨active, _⟩ := atEnd.state.ids
  have small : frames.length < 36 := atEnd.small
  have bound : ids.length < 4 := atEnd.bound
  have back := code.revisit.again code.toRanges atEnd.abi atEnd.stack atEnd.machine
    small bound regs hit active slot.range.resume slot.width (Nat.le_add_left _ _)
  have fits : left+1+1 < 65536 := by
    have countEq : readLE m 2 (w 12+12*frames.length+34) = left+1+1 := slot.count
    rw [← countEq]
    exact read_fits m 2 _
  have result := atEnd.state.revisit (left := left+1) atEnd.stack atEnd.abi atEnd.machine
    small bound (by omega)
  refine ⟨_, EndWrites.rewind atEnd.low atEnd.args atEnd.call small bound, back, ?_, ?_, ?_, fun _ => .cons _ _ _ _⟩
  · refine ⟨?_, result.limit, result.depth, result.loops, result.frames, result.ids⟩
    have pos := result.cursor
    simp only [repeatFrame, Prefix.stop, Nat.add_sub_cancel] at pos
    exact pos
  · have := atEnd.machine.state
    dsimp only [afterAgain, advanced]
    rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (ord+1).toNat_lt
  intro _
  have := atEnd.machine.state
  dsimp only [afterAgain, advanced, counted]
  iterate 4 rw [read_disjoint _ _ _ _ _ _ (by omega)]
  exact (read_same _ _ (fun i lo hi => atEnd.savedOrdinal i (by omega) (by omega))).trans
    (atEnd.active (by simp))

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
