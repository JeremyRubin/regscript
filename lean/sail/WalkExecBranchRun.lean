import WalkExecCursor
import WalkExecBranchResume
import WalkExecSelections

/-! IF charges only the dispatch. The resolver can use the active
  ordinal or establish that the selected value needs no loop. -/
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
variable {policy take : Nat}

structure BranchCode (text bytes : List Nat) (addr start reader : Nat) : Prop where
  address : addr = 0x1b078
  constants : SourceOp.Data bytes
  branch : ∃ compact source, Conditional.Execution text start reader compact source ∧
    SourceOp.AccessCode (loadLinked text 0) source

theorem LiveFrames.matchOrdinal (data : LiveFrames v m cur frames ids) :
    ids.head? = none ∨ ids.head? = currentOrdinal v m := by
  cases ids with
  | nil => exact .inl rfl
  | cons i rest =>
    have outer : readLE m 1 (v 10+72) = (i::rest).headD 0 := data.stack.outer
    rw [currentOrdinal, data.active (by simp), if_neg (by decide), outer]
    exact .inr rfl

theorem LiveFrames.ordinal (live : LiveFrames v m cur frames ids)
    (inactive : ids = [] → readLE m 1 (v 10+73) = 0) :
    currentOrdinal v m = ids.head? := by
  cases ids with
  | nil => rw [currentOrdinal, if_pos (inactive rfl)]; rfl
  | cons i rest =>
    have outer : readLE m 1 (v 10+72) = (i::rest).headD 0 := live.stack.outer
    rw [currentOrdinal, live.active (by simp), if_neg (by decide), outer]
    rfl

theorem BeforeArgs.ordinal (same : BeforeArgs v a m) (entry : DequeCaller domain v caller pc) :
    currentOrdinal v a = currentOrdinal v m := by
  have := entry.high
  have := entry.top
  have := entry.machine
  have keep (n : Nat) (h : n = 72 ∨ n = 73) :
      readLE a 1 (v 10+n) = readLE m 1 (v 10+n) :=
    read_same _ _ (fun k lo hi => same k (by omega) (by omega) (by omega))
  rw [currentOrdinal, keep 73 (.inr rfl), keep 72 (.inl rfl)]
  rfl

theorem AtRange.branch {answer : Option Bool}
    (before : AtRange text domain s v caller pc site start owner program count addr bytes
      cur fs frames ids m work calls)
    (code : ControlCode text bytes addr site start l policy take reader)
    (linked : BranchCode text bytes addr start reader)
    (entry : DequeCaller domain v caller pc)
    (deep : ∀ f ∈ fs, f.depth ≤ cur.depth)
    (room : ifs frames < 32) (head : cur.rest program = 0x53::sel::bs) (read : x.Read bs)
    (choose : ∀ {w a source}, TableArgs domain v w → ExecCall v w site owner →
      ControlWrites v a m →
      SourceOp.AccessCode (loadLinked text 0) source →
      ∃ value, Conditional.Resolve text domain w a source (currentOrdinal v m) sel value ∧
        value.bind (ReleaseControl.branchTruth sel) = answer) :
    ∃ a, match (if work.remaining.toNat = 0 then none else answer) with
      | none => RangeWrites v a m ∧ ThroughFree text domain s v caller pc a site owner false
      | some yes => ControlWrites v a m ∧ currentOrdinal v a = currentOrdinal v m ∧
          AtRange text domain s v caller pc site start owner program count addr bytes
            (cur.branchArm x yes) fs (branchFrame cur x::frames) ids a
            (Batch.unitCost work) (calls+1) := by
  have eq := linked.address
  subst addr
  by_cases empty : work.remaining.toNat = 0
  · have size := before.1.2.driver.unread
    rw [head, List.length_cons] at size
    rw [if_pos empty]
    exact before.1.depleted code.finish code.headers.cost entry (by omega) empty
  rw [if_neg empty]
  have pending : Pending (poolBase v) 0x53 :=
    ⟨fun h => by unfold poolBase at h; omega, fun _ => by decide⟩
  obtain ⟨_, a, step, writes, live⟩ :=
    before.1.paid code.headers entry before.2 head pending empty
  obtain ⟨_, _, branch, access⟩ := linked.branch
  obtain ⟨_, resolve, selected⟩ := choose step.args step.call writes.control access
  rw [← writes.ordinal entry] at resolve
  have rest := Suspended.rest_after head
  have reply := step.branchReply entry live room rest read code.headers branch linked.constants resolve
  rw [selected] at reply
  cases answer with
  | none =>
    obtain ⟨z, same, done⟩ := step.branchInvalid code.finish reply
    exact ⟨z, same.range.trans writes.control.range, done⟩
  | some yes =>
    obtain ⟨z, change, loop, state, data, ordinal⟩ :=
      step.branchEnter entry live room rest read code.finish reply
    exact ⟨z, change.trans writes.control, ordinal.trans (writes.ordinal entry),
      loop.nested code.driver entry state (fun f mem => Nat.lt_succ_of_le (deep f mem)), data⟩

theorem AtRange.branchStart {track : Prop} {answers : UInt8 → Option Nat → Option Bool}
    (before : AtRange text domain s v caller pc site start owner program count addr bytes
      cur fs frames ids m work calls)
    (code : ControlCode text bytes addr site start l policy take reader)
    (linked : BranchCode text bytes addr start reader)
    (entry : DequeCaller domain v caller pc)
    (deep : ∀ f ∈ fs, f.depth ≤ cur.depth)
    (room : ifs frames < 32) (head : cur.rest program = 0x53::sel::bs) (read : x.Read bs)
    (reads : RangeReads text domain v m answers) (selected : answers sel ids.head? = some yes)
    (idle : track → Inactive v m ids) :
    ChargedRun text domain s v caller pc m site owner work calls 1 1
      (WithInactive track v ids (AtRange text domain s v caller pc site start owner program count addr bytes
        (cur.branchArm x yes) fs (branchFrame cur x::frames) ids)) := by
  have result := before.branch (answer := some yes) code linked entry deep room head read
    (fun args call change access => reads change.range args call access selected before.2.matchOrdinal)
  rw [ChargedRun]
  split
  · rw [if_neg (by omega)] at result
    obtain ⟨a, change, eq, after⟩ := result
    refine ⟨a, change.range, after, ?_⟩
    intro h empty
    unfold currentOrdinal at eq
    rw [if_pos (idle h empty)] at eq
    split at eq
    · assumption
    contradiction
  rw [if_pos (by omega)] at result
  exact result

theorem AtRange.branchExit
    (inside : AtRange text domain s v caller pc site start owner program count addr bytes
      (cur.armEnd x yes) fs (branchFrame cur x::frames) ids m work calls)
    (code : ControlCode text bytes addr site start l policy take reader)
    (entry : DequeCaller domain v caller pc)
    (valid : (cur.branchTail x).valid program) :
    ∃ a, ControlWrites v a m ∧
      AtCursor text domain s v caller pc site start owner program count addr bytes
        (cur.branchTail x) fs frames ids a work calls ∧ (Inactive v m ids → Inactive v a ids) := by
  obtain ⟨a, change, loop, state, data, idle⟩ :=
    inside.1.branchResume code.resume code.driver entry inside.2 valid
  exact ⟨a, change, ⟨loop.cursor code.driver entry state, data⟩, idle⟩

theorem AtCursor.branchEnd
    (inside : AtCursor text domain s v caller pc site start owner program count addr bytes
      (cur.armEnd x yes) fs (branchFrame cur x::frames) ids m work calls)
    (code : ControlCode text bytes addr site start l policy take reader)
    (entry : DequeCaller domain v caller pc)
    (deep : ∀ f ∈ fs, f.depth ≤ cur.depth)
    (valid : (cur.branchTail x).valid program) :
    ∃ a, ControlWrites v a m ∧
      AtCursor text domain s v caller pc site start owner program count addr bytes
        (cur.branchTail x) fs frames ids a work calls ∧ (Inactive v m ids → Inactive v a ids) := by
  have arm := inside.deeper (fun f h => Nat.lt_succ_of_le (deep f h))
  exact arm.branchExit code entry valid

theorem AtRange.branchEnd
    (inside : AtRange text domain s v caller pc site start owner program count addr bytes
      (cur.armEnd x yes) fs (branchFrame cur x::frames) ids m work calls)
    (code : ControlCode text bytes addr site start l policy take reader)
    (entry : DequeCaller domain v caller pc)
    (deep : ∀ f ∈ fs, f.depth < cur.depth)
    (valid : (cur.branchTail x).valid program) :
    ∃ a, ControlWrites v a m ∧
      AtRange text domain s v caller pc site start owner program count addr bytes
        (cur.branchTail x) fs frames ids a work calls ∧ (Inactive v m ids → Inactive v a ids) := by
  obtain ⟨a, change, after, idle⟩ := inside.branchExit code entry valid
  exact ⟨a, change, after.deeper deep, idle⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
