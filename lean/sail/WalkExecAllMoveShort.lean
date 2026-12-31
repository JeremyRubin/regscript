import WalkExecMoveMissing
import WalkExecMoveMeter

/-! An available MOVE source can still exhaust the balance. This case
  precedes the destination width test, including for bank operands. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 4200000

open Verifier CSource.Charge ReleaseBatch

variable {domain : Nat → Prop} {s : Cpu} {v w caller : Registers} {m : RAM}
  {text bytes : List Nat} {pc site start byte policy owner count workspace width : Nat}
  {operand source writer cell : Nat} {program bs xs : Bytes} {b sel : UInt8} {work : Work}
  {calls : UInt32} {cur : Suspended} {fs : List Suspended} {l : BatchId.Site} {take reader : Nat}
  {file : Register → Bytes} {banks : List ReleaseMachine.Bank}

theorem Instruction.shortMove
    (step : Instruction text domain s v w caller pc m site start owner program count 0x1b4f0 bytes
      work calls cur fs b (0x15::sel::bs))
    (code : ControlCode text bytes 0x1b4f0 site start l policy take reader)
    (move : MoveCode text start byte policy)
    (linked : PolicyOp.Move.Linked text bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked text 0) source)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v (caller 11) program.length bytes.length workspace width)
    (reads : OperandReads text domain v m file banks)
    (family : b.toNat / 16 = 11)
    (value : SourceOp.value file banks (currentOrdinal v m) sel = some xs)
    (short : work.remaining.toNat < VM.units xs.length)
    (head : cur.rest program = 0x15::sel::bs) :
    FailedRange text domain s v caller pc m site owner := by
  obtain ⟨_, t, a, frame, call, kind, state, args, hit⟩ :=
    step.moveCall move entry space head family
  have stack := space.stack entry frame call
  have machine := call.verifyMachine entry frame state.budget
  have := stack.top
  have := call.top
  have := step.args.sp
  have := call.reader.trans step.call.reader
  have := machine.above
  have := args.rom
  have := space.rom
  have writes : PolicyRead v (PolicyOp.verifyRAM t cur.len (sel::bs) a) a :=
    fun i scratch pos => PolicyOp.verifyRAM.keep stack (by omega) (by omega)
  have result := linked.move.run (value := some xs) linked.image hit stack call.kind machine
    args.header args.above args.below args.wire args.input args.apart state.rom.toRodata
    (by omega) (by
      intro u n invoked next
      have same := invoked.target.trans (call.machine.trans step.call.machine)
      have scratch : v 2-writerDepth ≤ u 12 ∧ u 12+16 ≤ v 2 := by rw [invoked.out]; omega
      have input := state.operandInputs (depth := writerDepth) entry linked.constants
        (space.rom.imp (fun h => Nat.le_trans h (Nat.sub_le_sub_left
          (show writerDepth ≤ execStackDepth by decide) _)) And.left) writes same scratch
      have read := reads (writes.range.trans kind.range) same scratch linked.select access
        linked.image next invoked.args input
      rwa [kind.before.ordinal entry, value] at read)
  obtain ⟨p, span⟩ := result
  obtain ⟨changed, _⟩ := call.meter frame entry space state head p xs.length
  simp only [PolicyOp.Move.AtSpan, short, ↓reduceIte] at span
  have status := frame.packedPolicyStatus code.effect changed.spills span
  exact ⟨_, changed.range.trans kind.range,
    (status.failed code.finish.status code.finish.image (by decide) (by decide)).free
      code.finish.status code.finish.exit code.finish.image⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
