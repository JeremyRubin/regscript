import WalkExecBranchRead

/-! Restart the deque in the chosen IF arm. The frame push neither
  charges a second dispatch nor modifies the enclosing loop state. -/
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

def branchFrame (cur : Suspended) (x : BranchPrefix) :=
  Conditional.continuation cur.len (x.stop cur.len)

theorem Instruction.branchEnter
    (step : Instruction text domain s v w caller pc m site start owner program count 0x1b078 bytes
      work calls cur fs 0x53 (sel::bs))
    (entry : DequeCaller domain v caller pc) (data : LiveFrames v m cur frames ids)
    (room : ifs frames < 32) (head : cur.rest program = sel::bs) (read : x.Read bs)
    (finish : ExecFinish text site start)
    (reply : Conditional.BranchReply text domain s w (site+214) m frames.length cur.len
      (x.first cur.len) (x.splitPC cur.len) (x.stop cur.len) (some yes)) :
    ∃ a, ControlWrites v a m ∧ AtLoop text domain s v caller pc a site owner ∧
      ExecutionState domain v a (caller 11) program count 0x1b078 bytes
        work calls (cur.branchArm x yes) fs ∧
      LiveFrames v a (cur.branchArm x yes) (branchFrame cur x::frames) ids ∧
      currentOrdinal v a = currentOrdinal v m := by
  obtain ⟨a, same, cursor, back⟩ := reply
  let z := Conditional.branchState w frames.length cur.len (x.splitPC cur.len) (x.stop cur.len) yes a
  have small : frames.length < 36 := by
    have := data.count
    have := data.limited
    have := execution_depth frames
    omega
  have fits : cur.len < 2^32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) step.state.driver.bounds.2)
      step.state.driver.data.bytes.small
  have full : x.stop cur.len ≤ cur.len := by
    have size := step.state.driver.unread
    rw [head, List.length_cons] at size
    have := read.suffix.length_le
    have := read.valid
    unfold BranchPrefix.stop BranchPrefix.splitPC BranchPrefix.first
    omega
  have before : LiveFrames v a cur frames ids := data.read entry
    (fun k sp pc _ => step.call.branchRead step.args same k (by omega) pc) rfl
  have fields : ExecStack w a frames ids :=
    execStackAt (v := execView v) step.call.reader step.call.machine before.stack
  have result := Conditional.branchState.resident (yes := yes) small data.limited fits
    (Nat.le_add_right _ _) full fields cursor
  have change := step.call.branchWrites (n := frames.length) (len := cur.len)
    (mid := x.splitPC cur.len) (stop := x.stop cur.len) (yes := yes) step.args same small
  have writes : EndWrites v z m := fun k sp fields _ => change k sp fields
  have out := step.status (status := 3) (writes.control.spills entry) back
  have := entry.machine
  have := entry.top
  have := entry.high
  have keep (k : Nat) : readLE z 1 (v 10+k) = readLE m 1 (v 10+k) :=
    read_same _ _ (fun i lo hi => change i (by omega) (by omega))
  have now : ExecStack w z (branchFrame cur x::frames) ids :=
    ⟨result.depth, result.loops, result.frames, result.ids, by
      rw [step.call.machine, keep]
      exact data.stack.outer⟩
  have live : LiveFrames v z (cur.branchArm x yes) (branchFrame cur x::frames) ids := by
    refine ⟨congrArg Nat.succ data.level, execStackAt (w := execView v) step.call.reader.symm
      step.call.machine.symm now, ?_, ?_, data.limited, ?_, fun ne => (keep _).trans (data.active ne)⟩
    · exact (read_same _ _ (fun k lo hi => change k (by omega) (by omega))).trans data.definition
    · simpa [branchFrame, Conditional.continuation, loops] using data.count
    simpa [branchFrame, Conditional.continuation, ifs] using (show ifs frames ≤ 31 by omega)
  refine ⟨z, writes.control, out.more finish.status finish.image, ?_, live, ?_⟩
  · apply writes.control.state (f := cur.branchArm x yes) entry step.state
      (writes.counters entry step.state.budget) rfl
    · have := step.state.driver.bounds.2
      cases yes <;> simp only [Suspended.valid, Suspended.branchArm, BranchPrefix.stop,
        BranchPrefix.splitPC, Bool.false_eq_true, ↓reduceIte] at full ⊢ <;> omega
    · have limit := result.limit
      rw [step.call.reader] at limit
      exact limit
    · have pos := result.cursor
      rw [step.call.reader] at pos
      exact pos
    exact live.stack.depth.trans live.level.symm
  rw [currentOrdinal, keep, keep]
  rfl

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
