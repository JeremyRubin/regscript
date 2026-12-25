import WalkExecAllMoveShort
import ExecPolicySizeRun

/-! SIZE consumes a kind and selector, then writes either the decoded
  program length or the length of a resolved source. The dispatch
  debit stands unchanged in either case. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge ReleaseBatch

variable {domain : Nat → Prop} {s : Cpu} {v w caller : Registers} {m : RAM}
  {text bytes : List Nat} {pc site start byte policy owner count workspace width : Nat}
  {operand source writer cell word : Nat} {program bs : Bytes} {b sel : UInt8}
  {work : Work} {calls : UInt32} {cur : Suspended} {fs : List Suspended}
  {l : BatchId.Site} {take reader : Nat}
  {file : Register → Bytes} {banks : List ReleaseMachine.Bank}

theorem Instruction.sizeCall
    (step : Instruction text domain s v w caller pc m site start owner program count 0x1b078 bytes
      work calls cur fs b (11::sel::bs))
    (code : ControlCode text bytes 0x1b078 site start l policy take reader)
    (dispatch : MoveCode text start byte policy)
    (linked : PolicyOp.Size.Linked text bytes 0x1b078 policy operand source word)
    (move : PolicyOp.Move.Linked text bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked text 0) source)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v (caller 11) program.length bytes.length workspace width)
    (head : cur.rest program = 11::sel::bs)
    (reads : OperandReads text domain v m file banks)
    (family : b.toNat / 16 = 11) (length : readLE m 8 (v 10+88) = program.length) :
    match (if sel = 15 then some program.length
           else (SourceOp.value file banks (currentOrdinal v m) sel).map List.length) with
    | none => FailedRange text domain s v caller pc m site owner
    | some n =>
      ∃ a z t, ReadStep v a m ∧
        ExecutionState domain v a (caller 11) program count 0x1b078 bytes
          work calls ((cur.afterId program).afterId program) fs ∧
        WalkCaller domain v w t caller pc z site owner ∧
        PackedCall domain w t (site+214) (start+538) b 11 z ∧ WalkSpills v a z ∧
        PolicyOp.Size.AtWord text domain s t (start+538) word a n := by
  obtain ⟨abi, input⟩ := step.call.active step.args entry step.state.driver
  rw [head] at input
  obtain ⟨z, same, data, selected⟩ := dispatch.readKind step.hit abi input family
    (by unfold poolBase; omega)
  rw [show PackedPolicy.target 11 = 564 by decide +kernel] at selected
  obtain ⟨_, t, call, hit⟩ := dispatch.transfer selected abi step.call.execute
  obtain ⟨saved, writes, state, args⟩ := step.afterKind entry space head abi same data
    call.toFrame call.machine call.reader
  have stack := space.stack entry saved call
  have machine := call.verifyMachine entry saved state.budget
  have := stack.top
  have := call.top
  have := step.args.sp
  have rd := call.reader.trans step.call.reader
  have := machine.above
  have := args.rom
  have := space.rom
  have target := call.machine.trans step.call.machine
  have size : readLE z 8 (t 10+88) = program.length := by
    rw [target]
    have := entry.top
    have := entry.high
    have := entry.machine
    exact (read_same _ _ (fun i lo hi => writes i (by omega) (by omega))).trans length
  have held : PolicyRead v (PolicyOp.verifyRAM t cur.len (sel::bs) z) z :=
    fun i scratch pos => PolicyOp.verifyRAM.keep stack (by omega) (by omega)
  obtain ⟨a, span, result⟩ := linked.run
    (value := SourceOp.value file banks (currentOrdinal v m) sel)
    move.move.entry move.image hit stack call.kind machine size args.header args.above args.below
    args.wire args.input args.apart state.rom.toRodata (by omega) (by
      intro u k machine out invoked next
      have scratch : v 2-writerDepth ≤ u 12 ∧ u 12+16 ≤ v 2 := by rw [out]; omega
      have input := state.operandInputs entry move.constants (by omega) held
        (machine.trans target) scratch
      rw [writes.before.ordinal entry] at input
      exact reads (held.range.trans writes.range) (machine.trans target) scratch move.select
        access move.image next invoked input)
  have changed : PolicyRead v a z :=
    fun i aware pos => (span i (by omega)).trans (held i aware pos)
  split
  · next missing =>
      rw [missing] at result
      have status := saved.verifyStatus code.effect changed.spills result
      exact ⟨_, changed.range.trans writes.range,
        (status.failed code.finish.status code.finish.image (by decide) (by decide)).free
          code.finish.status code.finish.exit code.finish.image⟩
  next n found =>
    rw [found] at result
    refine ⟨a, z, t, fun i sp pos _ =>
      (changed i (by omega) pos).trans (writes i (by omega) pos), ?_, saved, call,
      changed.spills, result⟩
    have := space.room
    have := space.wire
    have clear : PolicySpace domain v (caller 11) program.length 0x1b078 bytes.length :=
      ⟨by omega, fun i lo hi => space.mapped i (by omega) (by omega), by omega, by omega⟩
    apply changed.executed entry clear state
    have cursor := state.driver.unread
    have after := Suspended.rest_after head
    rw [after] at cursor
    have valid := state.driver.bounds.1
    have stop := state.driver.bounds.2
    simp only [Suspended.afterId] at stop
    have := state.driver.data.bytes.small
    rw [read_same _ _ (fun i lo hi => span i (by omega)), PolicyOp.verifyRAM,
      OperandReader.advance, rd]
    have pos : cur.len-(sel::bs).length+1 = ((cur.afterId program).afterId program).pos := by
      change (cur.afterId program).len-(sel::bs).length+1 =
        (cur.afterId program).pos + min 1 ((cur.afterId program).rest program).length
      rw [after, List.length_cons]
      rw [List.length_cons] at cursor
      omega
    rw [← pos]
    exact read_store _ _ _ _ (by rw [List.length_cons]; omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
