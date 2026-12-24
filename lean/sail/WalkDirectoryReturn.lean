import WalkDirectoryScan

/-! An early status exits run_deque_program through the common return.
  The two stack adjustments free 20,544 and 2,032 bytes respectively. -/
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

def dequeSlots : List (Nat × Nat) :=
  [(1,2024), (8,2016), (9,2008), (18,2000), (19,1992), (20,1984), (21,1976),
    (22,1968), (23,1960), (24,1952), (25,1944), (26,1936), (27,1928)]

theorem dequeSlots.inside : ∀ x ∈ dequeSlots, x.2+8 ≤ 2032 := by decide

def freeLocal (op : Alu) (w : Registers) :=
  let size := op.plus 20480 64
  put (put (put w 11 20480) 11 size) 2 (op.plus (w 2) size)

def markerBit (op : Alu) (w : Registers) :=
  let delta := op.plus (w 10) (2^64-2)
  put (put w 10 delta) 10 (op.ltU delta 1)

structure DequeExit (code : List Insn) (site : Nat) : Prop where
  early : ∀ op w, runSegment code op 3 (site+59) w =
    .tail (address (site+136)) (markerBit op w)
  free : ∀ op w, runSegment code op 3 (site+136) w =
    .tail (address (site+139)) (freeLocal op w)
  pop : Link.Epilogue code (site+139) 2032 dequeSlots

structure DequeFrame (domain : Nat → Prop) (v r caller : Registers) (pc : Nat) (m : RAM) : Prop where
  sp : r 2 = v 2
  top : v 2+22576 = caller 2
  room : caller 2 < 2^64
  link : caller 1 = address pc
  fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ dequeSlots.map Prod.fst → r i = caller i
  saved : ∀ x ∈ dequeSlots, Mapped domain 8 (v 2+20544+x.2) ∧
    readLE m 8 (v 2+20544+x.2) = caller x.1

variable {caller : Registers} {pc : Nat}

theorem DequeFrame.steady (frame : DequeFrame domain v r caller pc m) (regs : Steady r t) :
    DequeFrame domain v t caller pc m := by
  refine ⟨(regs 2 (by decide) rfl (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans frame.sp, frame.top, frame.room, frame.link, ?_, frame.saved⟩
  intro i quiet other free
  have used : i ≠ 1 ∧ i ≠ 9 ∧ i ≠ 18 ∧ i ≠ 19 ∧ i ≠ 21 ∧ i ≠ 22 := by
    simp [dequeSlots] at free
    omega
  exact (regs i used.1 quiet (by omega) (by omega) (by omega) (by omega) (by omega)).trans
    (frame.fixed i quiet other free)

theorem DequeFrame.preflight (frame : DequeFrame domain v r caller pc m) (args : TableArgs domain v r)
    (changes : RowChanges v 0 n z (installed v m)) (small : n ≤ 255) (regs : Steady r t) :
    DequeFrame domain v t caller pc z := by
  have next := frame.steady regs
  refine ⟨next.sp, next.top, next.room, next.link, next.fixed, ?_⟩
  have := args.state
  intro x mem
  obtain ⟨mapped, value⟩ := next.saved x mem
  refine ⟨mapped, (read_same _ _ ?_).trans value⟩
  intro k lo hi
  rw [changes k (by omega) (by omega) (by intro j _ bound; unfold row; omega),
    installed, store_outside _ _ _ _ _ (by omega)]

theorem DequeExit.finish (code : DequeExit (loadLinked text 0) site)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (site+136) r m)
    (frame : DequeFrame domain v r caller pc m) :
    ∃ t, Preserved caller t ∧ t 10 = r 10 ∧
      Link.AtPC text domain s (fuel+3+15) pc t m := by
  have first := hit.then_tail image (by decide) (code.free rv r)
  have := frame.room
  have := frame.top
  have sp : freeLocal rv r 2 = v 2+20544 := by
    change rv.plus (r 2) 20544 = _
    rw [frame.sp]
    exact Nat.mod_eq_of_lt (by omega)
  apply code.pop.run image first (by rw [sp]; exact frame.top) frame.room frame.link
    (by decide) (by decide) (by decide)
  · intro i quiet ne free
    have temp : i ≠ 11 := by simp [volatile] at quiet; omega
    simp only [freeLocal, put, ne, temp, ↓reduceIte]
    exact frame.fixed i quiet ne free
  intro x mem
  rw [sp]
  exact ⟨dequeSlots.inside _ mem, frame.saved x mem⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
