import WalkExecTests
import WalkExecSourceReads

/-! Supply a successful condition or the source view for a funded
  VERIFY after any sequence of control and policy writes. -/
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
open ReleaseBatch
variable {t u r : Registers} {fuel operand : Nat}
  {banks : List ReleaseMachine.Bank} {file : Register → Bytes}

variable {track : Prop} {answers : Tests}

theorem OperandReads.conditions (reads : OperandReads text domain v m file banks)
    (entry : DequeCaller domain v caller pc) : ExactReads text domain v m file banks := by
  intro a w site owner source sel ord writes args call access
  refine ⟨SourceOp.value file banks ord sel, ?_, rfl⟩
  intro b t s fuel pc same machine dest common image hit abi input
  have change : ControlWrites v b a := fun i sp cursor _ _ =>
    call.branchRead args same i sp (by omega)
  have := entry.low
  have := args.sp
  change t 12 = w 2-80-80+8 at dest
  exact reads (change.range.trans writes) (machine.trans call.machine) (by omega)
    common access image hit abi input

structure RangeInputs (text bytes : List Nat) (addr policy : Nat)
    (domain : Nat → Prop) (v : Registers) (m : RAM) (track : Prop) (answers : Tests) : Prop where
  branch : RangeReads text domain v m answers.branch
  verify : ∀ {sel ord cost}, answers.verify sel ord = some cost →
    track ∧ VerifyBlocks text bytes addr policy ∧
    ∃ file banks, OperandReads text domain v m file banks ∧
      verifyCost (SourceOp.value file banks ord sel) = some cost

theorem RangeInputs.keep (reads : RangeInputs text bytes addr policy domain v m track answers)
    (same : RangeWrites v a m) : RangeInputs text bytes addr policy domain v a track answers := by
  refine ⟨RangeReads.keep reads.branch same, ?_⟩
  intro sel ord cost paid
  obtain ⟨h, code, file, banks, read, ok⟩ := reads.verify paid
  exact ⟨h, code, file, banks, read.keep same, ok⟩

theorem RangeInputs.immediate :
    RangeInputs text bytes addr policy domain v m False Tests.immediate := by
  refine ⟨RangeReads.immediate, ?_⟩
  intro sel ord cost h
  change none = some cost at h
  contradiction

theorem RangeInputs.sources (entry : DequeCaller domain v caller pc)
    (blocks : VerifyBlocks text bytes addr policy)
    (reads : OperandReads text domain v m file banks) :
    RangeInputs text bytes addr policy domain v m True (Tests.sources file banks) :=
  ⟨ExactReads.defined (reads.conditions entry),
    fun h => ⟨trivial, blocks, file, banks, reads, h⟩⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
