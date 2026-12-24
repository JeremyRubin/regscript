import WalkExecBranchEnter
import WalkExecEndStep

/-! Pop an exhausted branch at the saved position, including when
  the selected arm has no instructions. No dispatch is charged. -/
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
  {x : BranchPrefix} {n len : Nat} {ord : UInt8}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {f : Suspended}
variable {l : Site} {sel : UInt8} {left right mid stop pos compact source : Nat}
  {yes : Bool} {rest body : List UInt8} {z : RAM}
variable {t : Cpu} {origin : Nat}

def Suspended.armEnd (cur : Suspended) (x : BranchPrefix) (yes : Bool) :=
  {cur.branchArm x yes with pos := (cur.branchArm x yes).len}

theorem EndAt.popIf
    (atEnd : EndAt domain t v w m site start owner origin (cur.armEnd x yes)
      (branchFrame cur x :: frames) ids)
    (code : Continuations text start) :
    EndBack text domain t v w m site (cur.branchTail x) frames ids ids := by
  obtain ⟨slot, _⟩ := atEnd.state.frames
  have small : frames.length < 36 := atEnd.small
  have back := code.toRanges.branch atEnd.ready atEnd.ram atEnd.abi atEnd.input atEnd.stack
    small atEnd.state.depth slot.count slot.range
  rw [afterIf, if_neg (fun k => k.1 atEnd.call.execute)] at back
  refine ⟨_, (EndWrites.save atEnd.low atEnd.args).restore atEnd.call, back,
    atEnd.state.popIf atEnd.stack atEnd.abi small atEnd.bound, ?_, ?_, ?_⟩
  · have := atEnd.machine.state
    unfold restoreRange
    iterate 3 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact (read_same _ _ (fun i lo hi => atEnd.savedOrdinal i (by omega) (by omega))).trans
      atEnd.ordinal
  · intro ne
    have := atEnd.machine.state
    unfold restoreRange
    iterate 3 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact (read_same _ _ (fun i lo hi => atEnd.savedOrdinal i (by omega) (by omega))).trans
      (atEnd.active ne)
  intro idle empty
  have := atEnd.machine.state
  unfold restoreRange
  iterate 3 rw [read_disjoint _ _ _ _ _ _ (by omega)]
  exact (read_same _ _ (fun i lo hi => atEnd.savedOrdinal i (by omega) (by omega))).trans
    (idle empty)

theorem AtWalk.branchResume
    (walk : AtWalk text domain s v caller pc m site start owner program count addr bytes
      work calls (cur.armEnd x yes) fs)
    (code : Continuations text start) (driver : DriverCode text site start l)
    (entry : DequeCaller domain v caller pc)
    (data : LiveFrames v m (cur.armEnd x yes) (branchFrame cur x::frames) ids)
    (valid : (cur.branchTail x).valid program) :
    ∃ a, ControlWrites v a m ∧ AtLoop text domain s v caller pc a site owner ∧
      ExecutionState domain v a (caller 11) program count addr bytes work calls (cur.branchTail x) fs ∧
      LiveFrames v a (cur.branchTail x) frames ids ∧ (Inactive v m ids → Inactive v a ids) := by
  refine walk.resume driver.status driver.image entry data rfl rfl valid ?_ ?_ data.limited ?_
    (fun atEnd => atEnd.popIf code)
  · exact Nat.succ.inj data.level
  · simpa [branchFrame, Conditional.continuation, loops] using data.count
  have h := data.branches
  simp [branchFrame, Conditional.continuation, ifs] at h
  unfold ifs
  omega

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
