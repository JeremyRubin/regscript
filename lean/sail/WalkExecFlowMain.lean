import WalkExecFlowReplayMain
import WalkExecFlowFinish
import WalkExecFlowExecute

/-! Start main with the installed banks and empty resident registers.
  Match the linked return to replay through nested MOVEs, IF and REPEAT. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId Verifier CSource.Charge ReleaseBatch Native.Execute
open ReleaseInterpreter (initialBanks)

variable {domain : Nat → Prop} {v caller : Registers} {text bytes : List Nat}
  {pc site start policy workspace width slots fee length pos : Nat}
  {l : Site} {byte operand source writer cell take reader : Nat}
  {program stream : List UInt8} {work : Work} {initial : RAM}
  {dir : ReleaseControl.Directory} {out : Option FlowResult}
  {host : ReleaseMachine.Host} {services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State}

theorem SourceExecution.flow {svc : Option Link.Services} {extra : Nat → Prop}
    (entry : DequeCaller domain v caller pc)
    (arena : ArenaSpace domain v workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length 0x19188 bytes.length)
    (decision : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,fee))
    (enough : fee ≤ work.remaining.toNat)
    (gap : workspace+workspaceSize slots width ≤ v 2-execStackDepth ∨ v 2+22576 ≤ workspace)
    (endPtr : workspace+(3080+15*width) < 2^64)
    (ops : Flow width (initialBanks dir.banks) [] 0 (fun _ => []) dir.main out)
    (remaining : length = pos + stream.length)
    (model : MeteredEffects ((services {host with program}).located dir))
    (effect : CopyEffects ((services {host with program}).located dir))
    (code : ControlCode text bytes 0x19188 site start l policy take reader)
    (linked : BranchCode text bytes 0x19188 start reader)
    (blocks : VerifyBlocks text bytes 0x19188 policy)
    (move : MoveCode text start byte policy)
    (literal : PolicyOp.Move.Linked text bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked text 0) source)
    (space : MoveSpace domain v (caller 11) program.length bytes.length workspace width) :
    SourceExecution svc extra text domain v caller pc site start program dir 0x19188 bytes
      (bodyCost work fee) (readLE initial 4 (v 10+24)).toUInt32 workspace slots width length pos initial
      work (ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
        work.remaining.toNat) := by
  rw [preflightDecision.flow decision parsed ops remaining services host model effect]
  intro s a owner lengths storage before regs clear banks counters idle hash kept _ _ _ _ _ _ _
  let e : FlowContext :=
    ⟨text, domain, v, caller, pc, site, start, owner, program, dir.routines.length, bytes,
      workspace, slots, width, lengths, storage, initialBanks dir.banks, l, policy, take,
      reader, byte, operand, source, writer, cell, code, linked, blocks, move, literal,
      access, entry, space, arena, gap, endPtr, apart⟩
  have live : FlowLive e (mainReader dir) [] [] [] s a (bodyCost work fee)
      (readLE initial 4 (v 10+24)).toUInt32 (fun _ => []) :=
    ⟨before, regs, banks, clear, fun _ => idle⟩
  have run := ops.execute (e := e) live (by simp) rfl (mainReader.unread parsed)
  exact (run.finish (cur := mainReader dir) counters enough hash kept dir stream).memory.calls

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
