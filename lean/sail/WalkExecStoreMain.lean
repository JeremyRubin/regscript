import WalkExecStoreTail
import WalkExecMainRange
import WalkExecStoreSequence
import WalkExecAssignListMain

/-! Relate a prefix of resident MOVEs and the subsequent source range
  to the release interpreter, including insufficient work at either
  debit and a false condition on the new value. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId Verifier CSource.Charge ReleaseBatch

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {v w t u caller : Registers}
  {text bytes : List Nat} {pc site start addr policy workspace width slots owner count index src : Nat}
  {program bs : List UInt8} {b sel : UInt8} {file : Register → Bytes}
  {cur : Suspended} {fs : List Suspended} {work next : Work} {calls : UInt32}
  {origin size romSize k : Nat}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {l : Site}
  {byte operand source writer cell take reader : Nat}
open SourceOp ReleaseInterpreter
variable {dir : ReleaseControl.Directory} {stream : List UInt8} {cost fee ticks length pos : Nat}
  {initial : RAM} {answer : Option ReleaseMachine.State}
  {host : ReleaseMachine.Host} {services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State}

theorem MoveSpace.toPolicySpace (space : MoveSpace domain v origin size romSize workspace width) :
    PolicySpace domain v origin size 0x1b078 romSize := by
  have := space.room
  have := space.wire
  have := space.rom
  exact ⟨by omega, fun k lo hi => space.mapped k (by omega) (by omega), by omega, by omega⟩

theorem SourceExecution.assigns
    (entry : DequeCaller domain v caller pc)
    (arena : ArenaSpace domain v workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length 0x1b078 bytes.length)
    (decision : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,fee))
    (enough : fee ≤ work.remaining.toNat)
    (gap : workspace+workspaceSize slots width ≤ v 2-768 ∨ v 2+22576 ≤ workspace)
    (endPtr : workspace+(4080+15*width) < 2^64)
    (range : MainRange width dir)
    (remaining : length = pos + stream.length)
    (model : MeteredEffects ((services {host with program}).located dir))
    (effect : CopyEffects ((services {host with program}).located dir))
    (code : ControlCode text bytes 0x1b078 site start l policy take reader)
    (linked : BranchCode text bytes 0x1b078 start reader)
    (blocks : VerifyBlocks text bytes 0x1b078 policy)
    (move : MoveCode text start byte policy)
    (literal : PolicyOp.Move.Linked text bytes policy operand source writer cell)
    (registers : SourceOp.RegisterCode (loadLinked text 0) source)
    (space : MoveSpace domain v (caller 11) program.length bytes.length workspace width) :
    SourceExecution text domain v caller pc site start program dir 0x1b078 bytes
      (bodyCost work fee) (readLE initial 4 (v 10+24)).toUInt32 workspace width length pos initial
      work (ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
        work.remaining.toNat) := by
  intro s a owner lengths storage before regs clear banks counters idle hash kept
  obtain ⟨bs, file, price, n, seq, ops⟩ := range
  have run := seq.execute before code move literal registers endPtr entry space arena gap apart
    regs (fun _ => idle) clear (mainReader.unread parsed)
  apply run.map
  rintro back ⟨z, writes, result⟩
  have kept' := kept.store writes
  split at result
  · rename_i short
    have fail := preflightDecision.assignsShort decision parsed seq short services host stream model effect
    exact ⟨z, by rw [fail]; exact result, kept', fun st eq => by simp [eq] at fail⟩
  rename_i funded
  obtain ⟨f, tail, afterMove, updated, inactive⟩ := result
  have reads : OperandReads text domain v z file (initialBanks dir.banks) :=
    OperandReads.sources entry arena (by omega) endPtr updated (banks writes)
  cases ops with
  | metered paid =>
    rw [preflightDecision.assignsMetered decision parsed seq paid remaining
      services host model effect]
    exact paid.afterAssigns afterMove tail entry code linked blocks space.toPolicySpace reads inactive
      (counters.keep fun k lo hi => writes.machine arena entry (by omega) (by omega)) enough
      (by omega) (fun k lo hi => (writes.machine arena entry lo (by omega)).trans (hash k lo hi))
      kept' stream
  | rejected bad =>
    have reject := bad.execute afterMove code linked blocks entry space.toPolicySpace (by simp) rfl
      tail reads inactive
    exact reject.result kept' (preflightDecision.assignsRejected decision seq bad
      services host stream model effect)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
