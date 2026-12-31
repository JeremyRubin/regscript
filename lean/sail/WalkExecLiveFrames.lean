import WalkExecControlWrites
import WalkExecUnread

/-! Relate the control frames carried between calls to the stack
  used by rs_walk_step. Only the machine and reader pointers matter
  when the register file changes between invocations. -/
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

private theorem framesAt (eq : w 12 = v 12) (fields : Frames v m frames) :
    Frames w m frames := by
  induction frames with
  | nil => trivial
  | cons frame frames ih =>
    obtain ⟨slot, rest⟩ := fields
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ih rest⟩
    · rw [eq]; exact slot.range.size
    · rw [eq]; exact slot.range.resume
    · rw [eq]; exact slot.outer
    · rw [eq]; exact slot.width
    rw [eq]; exact slot.count

private theorem ordinalsAt (eq : w 12 = v 12) (fields : Ids v m ids) :
    Ids w m ids := by
  induction ids with
  | nil => trivial
  | cons i ids ih =>
    obtain ⟨slot, rest⟩ := fields
    exact ⟨by rw [eq]; exact slot, ih rest⟩

theorem execStackAt (reader : w 12 = v 12) (machine : w 10 = v 10)
    (fields : ExecStack v m frames ids) : ExecStack w m frames ids :=
  ⟨by rw [reader]; exact fields.depth, by rw [reader]; exact fields.count,
    framesAt reader fields.frames, ordinalsAt reader fields.slots,
    by rw [machine]; exact fields.outer⟩

structure LiveFrames (v : Registers) (m : RAM) (cur : Suspended)
    (frames : List Saved) (ids : List Nat) : Prop where
  level : cur.depth = frames.length
  stack : ExecStack (execView v) m frames ids
  definition : readLE m 1 (v 2+10556) = 0
  count : loops frames = ids.length
  limited : ids.length ≤ 4
  branches : ifs frames ≤ 32
  active : ids ≠ [] → readLE m 1 (v 10+65) = 1

theorem LiveFrames.shared (data : LiveFrames v m cur frames ids) :
    SharedDepth v m cur ⟨ids.length, ifs frames⟩ := by
  refine ⟨?_, data.stack.count, data.definition, data.limited, data.branches⟩
  exact data.level.trans ((execution_depth frames).symm.trans
    ((Nat.add_comm _ _).trans (by rw [data.count])))

theorem LiveFrames.small (data : LiveFrames v m cur frames ids) : frames.length ≤ 36 := by
  have := data.count
  have := data.limited
  have := data.branches
  have := execution_depth frames
  omega

theorem LiveFrames.read (data : LiveFrames v m cur frames ids)
    (entry : DequeCaller domain v caller pc) (same : ReadStep v a m) (depth : f.depth = cur.depth) :
    LiveFrames v a f frames ids := by
  have := entry.machine
  have := entry.top
  have := entry.high
  refine ⟨depth.trans data.level, data.stack.keep data.small data.limited ?_,
    (same.control entry data.shared depth).definition, data.count, data.limited, data.branches,
    fun ne => (read_same _ _ (fun k lo hi => same k (by omega) (by omega) (by omega))).trans
      (data.active ne)⟩
  intro i where_
  change (v 2+10088+24 ≤ i ∧ i < v 2+10088+472) ∨ i = v 10+64 at where_
  exact same i (by omega) (by omega) (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
