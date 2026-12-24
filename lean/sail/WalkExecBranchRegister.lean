import WalkExecBranchRead
import SourceRegisterView

/-! Resolve a register condition using the caller's current view.
  The IF scratch and operand reads leave the dirty mask, register
  lengths, payloads and all machine pointers untouched. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}
variable {workspace index width dirty shadow : Nat}
open ReleaseBatch
variable {caller : Registers} {back slots : Nat} {file : Register → Bytes} {flag : Bool}
variable {ord : Option Nat} {site owner : Nat}

theorem CallRegisters.control (regs : CallRegisters v m workspace width file)
    (arena : ArenaSpace domain v workspace slots width) (entry : DequeCaller domain v caller back)
    (same : ControlWrites v a m) : CallRegisters v a workspace width file := by
  have := entry.high
  have := entry.top
  have := entry.machine
  obtain ⟨stack, machine⟩ := arena.safe
  unfold workspaceSize at stack machine
  refine ⟨⟨(read_same _ _ ?_).trans regs.fields.pool,
    (read_same _ _ ?_).trans regs.fields.shadow, (read_same _ _ ?_).trans regs.fields.pointer,
    (read_same _ _ ?_).trans regs.fields.size⟩, regs.view.keep (fun i h => same i (by omega) (by omega) (by omega) (by omega))⟩
  all_goals intros; apply same <;> omega

theorem CallRegisters.branchSource (regs : CallRegisters v m workspace width file)
    (code : SourceOp.RegisterCode (loadLinked text 0) source) (small : sel.toNat < 15)
    (arena : ArenaSpace domain v workspace slots width)
    (entry : DequeCaller domain v caller back) (endPtr : workspace+(4080+15*width) < 2^64)
    (args : TableArgs domain v w) (call : ExecCall v w site owner) :
    Conditional.Resolve text domain w m source ord sel (some (file ⟨sel.toNat, small⟩)) := by
  intro a t s fuel pc same machine dest common image hit abi _
  have current := regs.control (a := a) arena entry (fun i sp cursor _ _ =>
    call.branchRead args same i sp (by omega))
  have := entry.low
  have := args.sp
  change t 12 = w 2-80-80+8 at dest
  exact code.read common image hit abi small entry arena current
    (machine.trans call.machine) (by omega) endPtr

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
