import WalkExecBankView
import WalkExecBranchValue

/-! One IF dispatch against the release interpreter for any
  selector. Keep bank and register views and the enclosing ordinal
  available for the selected arm. -/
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
variable {policy take workspace slots width lengths storage : Nat}
  {st : ReleaseMachine.State} {e : ReleaseControl.Effects ReleaseMachine.State}
  {invoke : ReleaseControl.Invoke ReleaseMachine.State} {dir : ReleaseControl.Directory}
  {definition : Option Nat}

theorem LiveFrames.ordinal (live : LiveFrames v m cur frames ids)
    (inactive : ids = [] → readLE m 1 (v 10+73) = 0) :
    currentOrdinal v m = ids.head? := by
  cases ids with
  | nil => rw [currentOrdinal, if_pos (inactive rfl)]; rfl
  | cons i rest =>
    have outer : readLE m 1 (v 10+72) = (i::rest).headD 0 := live.stack.outer
    rw [currentOrdinal, live.active (by simp), if_neg (by decide), outer]
    rfl

theorem AtRange.sourceIf
    (before : AtRange text domain s v caller pc site start owner program count addr bytes
      cur fs frames ids m work calls)
    (code : ControlCode text bytes addr site start l policy take reader)
    (linked : BranchCode text bytes addr start reader)
    (entry : DequeCaller domain v caller pc)
    (deep : ∀ f ∈ fs, f.depth < cur.depth)
    (room : ifs frames < 32) (head : cur.rest program = 0x53::sel::bs) (read : x.Read bs)
    (inactive : ids = [] → readLE m 1 (v 10+73) = 0)
    (arena : ArenaSpace domain v workspace slots width)
    (endPtr : workspace+(4080+15*width) < 2^64)
    (regs : CallRegisters v m workspace width st.registers)
    (banks : BankView domain v m lengths storage st.banks)
    (balance : work.remaining.toNat = st.remaining) (counter : calls = st.dispatched.toUInt32)
    (model : MeteredEffects e) (invoke : ReleaseControl.Invoke ReleaseMachine.State)
    (dir : ReleaseControl.Directory) (definition : Option Nat) :
    ∃ a, match (ReleaseControl.frame dir definition ids.length 0x53 (sel::bs)).bind
        (ReleaseReplay.enter e invoke ids (ifs frames) cur.pos 0x53 st) with
      | none => ThroughFree text domain s v caller pc a site owner false
      | some (.branch yes u) =>
          ControlWrites v a m ∧ currentOrdinal v a = ids.head? ∧
          AtRange text domain s v caller pc site start owner program count addr bytes
            (cur.branchArm x yes) fs (branchFrame cur x::frames) ids a
            (Batch.unitCost work) (calls+1) ∧
          CallRegisters v a workspace width u.registers ∧
          BankView domain v a lengths storage u.banks ∧
          (Batch.unitCost work).remaining.toNat = u.remaining ∧ calls+1 = u.dispatched.toUInt32
      | some _ => False := by
  have ordinal := before.2.ordinal inactive
  have result := before.branch (answer := condition st ids sel)
    code linked entry deep room head read (by
      intro w a source args call change access
      rw [ordinal]
      exact ⟨_, BankView.branchSource (banks.keep change.range) (regs.control arena entry change)
        access arena entry endPtr args call, rfl⟩)
  rw [model.sourceIf ids (ifs frames) cur.pos read, ← balance]
  by_cases empty : work.remaining.toNat = 0
  · rw [if_pos empty] at result ⊢
    exact result
  rw [if_neg empty] at result ⊢
  cases selected : condition st ids sel with
  | none =>
    rw [selected] at result
    exact result
  | some yes =>
    rw [selected] at result
    obtain ⟨a, same, active, next⟩ := result
    refine ⟨a, same, active.trans ordinal, next, regs.control arena entry same,
      banks.keep same.range, unit_remaining empty, ?_⟩
    rw [counter]
    exact (UInt32.ofNat_add _ _).symm

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
