import WalkExecControlCode
import WalkExecBranchResume

/-! IF charges only the dispatch. For a defined immediate condition
  the current loop ordinal agrees with the release selector. With
  no enclosing loop a defined condition cannot require an ordinal. -/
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
  branch : ∃ compact source, Conditional.Execution text start reader compact source

theorem LiveFrames.outcome (data : LiveFrames v m cur frames ids)
    (selected : Conditional.outcome sel ids.head? = some yes) :
    Conditional.outcome sel (currentOrdinal v m) = some yes := by
  by_cases none : ids = []
  · subst ids
    have unused : sel.toNat ≠ 48 := by
      intro eq
      simp [Conditional.outcome, SourceOp.immediateValue, eq] at selected
    simpa [Conditional.outcome, SourceOp.immediateValue, unused] using selected
  have active := data.active none
  have outer : readLE m 1 (v 10+72) = ids.headD 0 := data.stack.outer
  rw [currentOrdinal, active, if_neg (by decide), outer]
  cases ids with
  | nil => contradiction
  | cons => exact selected

theorem AtRange.branchStart
    (before : AtRange text domain s v caller pc site start owner program count addr bytes
      cur fs frames ids m work calls)
    (code : ControlCode text bytes addr site start l policy take reader)
    (linked : BranchCode text bytes addr start reader)
    (entry : DequeCaller domain v caller pc)
    (deep : ∀ f ∈ fs, f.depth < cur.depth)
    (room : ifs frames < 32) (head : cur.rest program = 0x53::sel::bs) (read : x.Read bs)
    (kind : SourceOp.Immediate sel) (selected : Conditional.outcome sel ids.head? = some yes) :
    ChargedRun text domain s v caller pc m site owner work calls 1 1
      (AtRange text domain s v caller pc site start owner program count addr bytes
        (cur.branchArm x yes) fs (branchFrame cur x::frames) ids) := by
  have eq := linked.address
  subst addr
  rw [ChargedRun]
  split
  · rename_i funded
    have pending : Pending (poolBase v) 0x53 :=
      ⟨fun h => by unfold poolBase at h; omega, fun _ => by decide⟩
    obtain ⟨_, a, step, writes, live⟩ :=
      before.1.paid code.headers entry before.2 head pending (by omega)
    obtain ⟨_, _, branch⟩ := linked.branch
    have rest := Suspended.rest_after head
    have reply := step.branchReply entry live room rest read code.headers branch linked.constants
      (Conditional.Resolve.immediate kind)
    rw [show (SourceOp.immediateValue (currentOrdinal v a) sel).bind
        (ReleaseControl.branchTruth sel) = some yes from live.outcome selected] at reply
    obtain ⟨z, change, loop, state, data, _⟩ :=
      step.branchEnter entry live room rest read code.finish reply
    have kept := change.trans writes
    exact ⟨z, kept.table entry, kept.stream entry,
      loop.nested code.driver entry state (fun f mem => Nat.lt_succ_of_lt (deep f mem)), data⟩
  have size := before.1.2.driver.unread
  rw [head, List.length_cons] at size
  exact before.1.depleted code.finish code.headers.cost entry (by omega) (by omega)

theorem AtRange.branchEnd
    (inside : AtRange text domain s v caller pc site start owner program count addr bytes
      (cur.armEnd x yes) fs (branchFrame cur x::frames) ids m work calls)
    (code : ControlCode text bytes addr site start l policy take reader)
    (entry : DequeCaller domain v caller pc)
    (deep : ∀ f ∈ fs, f.depth < cur.depth)
    (valid : (cur.branchTail x).valid program) :
    ∃ a, ControlWrites v a m ∧
      AtRange text domain s v caller pc site start owner program count addr bytes
        (cur.branchTail x) fs frames ids a work calls := by
  obtain ⟨a, change, loop, state, data⟩ :=
    inside.1.branchResume code.resume code.driver entry inside.2 valid
  exact ⟨a, change, loop.nested code.driver entry state deep, data⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
