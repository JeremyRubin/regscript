import WalkExecMoveEntry
import WalkExecVerifyRun

/-! If the selected source is unavailable, MOVE returns false without
  charging for a span or invoking the destination writer. The same path
  covers an inactive loop, an absent bank slot and invalid selectors. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 4200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM}
  {text : List Nat} {pc p len start byte policy fuel d : Nat} {b : UInt8} {bs : List UInt8}

open CSource.Charge
variable {caller : Registers} {bytes : List Nat} {site owner count workspace slots width : Nat}
  {origin size romSize operand source writer cell : Nat} {program : List UInt8} {work : Work}
  {calls : UInt32} {cur : Suspended} {fs : List Suspended} {sel : UInt8}

open Native.Execute ReleaseBatch

variable {frames : List Saved} {ids : List Nat} {l : BatchId.Site} {take reader : Nat}
  {file : Register → Bytes} {banks : List ReleaseMachine.Bank}

theorem Instruction.missingMove
    (step : Instruction text domain s v w caller pc m site start owner program count 0x1b4d0 bytes
      work calls cur fs b (0x15::sel::bs))
    (code : ControlCode text bytes 0x1b4d0 site start l policy take reader)
    (move : MoveCode text start byte policy)
    (linked : PolicyOp.Move.Linked text bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked text 0) source)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v (caller 11) program.length bytes.length workspace width)
    (reads : OperandReads text domain v m file banks)
    (family : b.toNat / 16 = 11)
    (missing : SourceOp.value file banks (currentOrdinal v m) sel = none)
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
  have changed := writes.range.trans kind.range
  have reject : PolicyOp.Answer text domain s t (start+532)
      (PolicyOp.verifyRAM t cur.len (sel::bs) a) false := by
    refine linked.move.run (value := none) linked.image hit stack call.kind machine
      args.header args.above args.below args.wire args.input args.apart state.rom.toRodata
      (by omega) ?_
    intro u n invoked next
    have same := invoked.target.trans (call.machine.trans step.call.machine)
    have scratch : v 2-writerDepth ≤ u 12 ∧ u 12+16 ≤ v 2 := by rw [invoked.out]; omega
    have input := state.operandInputs (depth := writerDepth) entry linked.constants
      (space.rom.imp (fun h => Nat.le_trans h (Nat.sub_le_sub_left
        (show writerDepth ≤ execStackDepth by decide) _)) And.left) writes same scratch
    have read := reads changed same scratch linked.select access linked.image next invoked.args input
    rwa [kind.before.ordinal entry, missing] at read
  have status := frame.packedPolicyStatus code.effect writes.spills reject
  exact ⟨_, changed, (status.failed code.finish.status code.finish.image (by decide) (by decide)).free
    code.finish.status code.finish.exit code.finish.image⟩

theorem AtRange.missingMove
    (before : AtRange text domain s v caller pc site start owner program count 0x1b4d0 bytes
      cur fs frames ids m work calls)
    (code : ControlCode text bytes 0x1b4d0 site start l policy take reader)
    (move : MoveCode text start byte policy)
    (linked : PolicyOp.Move.Linked text bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked text 0) source)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v (caller 11) program.length bytes.length workspace width)
    (reads : OperandReads text domain v m file banks)
    (idle : Inactive v m ids)
    (family : b.toNat / 16 = 11)
    (missing : SourceOp.value file banks ids.head? sel = none)
    (head : cur.rest program = b::0x15::sel::bs) :
    FailedRange text domain s v caller pc m site owner := by
  by_cases empty : work.remaining.toNat = 0
  · have size := before.1.2.driver.unread
    rw [head, List.length_cons] at size
    exact before.1.depleted code.finish code.headers.cost entry (by omega) empty
  obtain ⟨_, _, step, paid, _⟩ := before.1.paid code.headers entry before.2 head
    (movePending family) empty
  have failed := step.missingMove code move linked access entry space
    (reads.keep paid.control.range) family
    (by rw [paid.ordinal entry, before.2.ordinal idle]; exact missing)
    (Suspended.rest_after head)
  exact failed.prepend paid.control.range

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
