import WalkExecStoreTail
import WalkExecMainRange

/-! Relate a leading packed MOVE and the subsequent source range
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

theorem SourceExecution.assign
    (entry : DequeCaller domain v caller pc)
    (arena : ArenaSpace domain v workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length 0x1b078 bytes.length)
    (decision : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,fee))
    (enough : fee ≤ work.remaining.toNat)
    (gap : workspace+workspaceSize slots width ≤ v 2-768 ∨ v 2+22576 ≤ workspace)
    (endPtr : workspace+(4080+15*width) < 2^64)
    (head : dir.main = b::0x15::sel::bs)
    (family : b.toNat / 16 = 11) (dst : b.toNat % 16 < 15)
    (lo : 16 ≤ sel.toNat) (hi : sel.toNat < 32)
    (ops : SourceRange (assignTest dir b sel) [] 0 bs)
    (remaining : length = pos + stream.length)
    (model : MeteredEffects ((services {host with program}).located dir))
    (effect : AssignEffects ((services {host with program}).located dir))
    (code : ControlCode text bytes 0x1b078 site start l policy take reader)
    (linked : BranchCode text bytes 0x1b078 start reader)
    (blocks : VerifyBlocks text bytes 0x1b078 policy)
    (move : MoveCode text start byte policy)
    (literal : PolicyOp.Move.Linked text bytes policy operand source writer cell)
    (space : MoveSpace domain v (caller 11) program.length bytes.length workspace width) :
    SourceExecution text domain v caller pc site start program dir 0x1b078 bytes
      (bodyCost work fee) (readLE initial 4 (v 10+24)).toUInt32 workspace width length pos initial
      work (ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
        work.remaining.toNat) := by
  intro s a owner lengths storage before regs clear banks counters idle hash kept
  have unread := (mainReader.unread parsed).trans head
  have run := before.assign code move literal entry space arena gap apart (by simp)
    regs (fun _ => idle) family dst (by simp [ordinarySlot, clear]) lo hi unread
  split at run
  · rename_i short
    exact .done (run.result kept (preflightDecision.assignShort decision parsed head family dst lo hi
      short services host stream model effect))
  rename_i funded
  apply run.map
  rintro back ⟨z, writes, afterMove, updated, inactive⟩
  have reads : OperandReads text domain v z (assignFile (fun _ => []) b sel) (initialBanks dir.banks) :=
    OperandReads.sources entry arena (by omega) endPtr updated (banks writes)
  have tail := Suspended.rest_assign unread
  have kept' := kept.store writes
  cases ops with
  | metered paid =>
    rw [preflightDecision.assignMetered decision parsed head family dst lo hi paid remaining
      services host model effect]
    exact paid.afterAssign afterMove tail entry code linked blocks space.toPolicySpace reads inactive
      (counters.keep fun k lo hi => writes.machine arena entry (by omega) (by omega)) enough
      (by omega) (fun k lo hi => (writes.machine arena entry lo (by omega)).trans (hash k lo hi))
      kept' stream
  | rejected bad =>
    have reject := bad.execute afterMove code linked blocks entry space.toPolicySpace (by simp) rfl
      tail reads inactive
    exact reject.result kept' (preflightDecision.assignRejected decision head family dst lo hi bad
      services host stream model effect)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
