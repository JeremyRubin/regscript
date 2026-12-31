import PolicyDataPush
import WalkExecAllBorrow
import WalkExecAllMoveShort

/-! A funded MOVE reaches the shared writer with a borrowed source,
  the selector consumed and the source-dependent fee debited. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 4200000

open Verifier CSource.Charge ReleaseBatch

variable {domain : Nat → Prop} {s : Cpu} {v w caller : Registers} {m : RAM}
  {text bytes : List Nat} {pc site start byte policy owner count workspace width : Nat}
  {operand source writer cell : Nat} {program bs xs : Bytes} {b sel : UInt8} {work : Work}
  {calls : UInt32} {cur : Suspended} {fs : List Suspended}
  {safe : Nat → Prop}

structure MoveAtWrite (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (v w t u caller : Registers) (pc site owner start policy writer : Nat)
    (b : UInt8) (m : RAM) (ptr : Nat) (xs : Bytes) : Prop where
  outer : WalkCaller domain v w t caller pc m site owner
  inner : PolicyOp.Move.Write domain t u (start+532) policy m ptr xs
  stack : t 2+96 = v 2
  machine : u 10 = v 10
  dest : u 11 = b.toNat%16
  hit : ∃ fuel, Link.AtPC text domain s fuel writer u m

theorem Instruction.writeMove
    (step : Instruction text domain s v w caller pc m site start owner program count 0x1b4f0 bytes
      work calls cur fs b (0x15::sel::bs))
    (move : MoveCode text start byte policy)
    (linked : PolicyOp.Move.Linked text bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked text 0) source)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v (caller 11) program.length bytes.length workspace width)
    (reads : Replay.ReadsPointer text domain v m sel xs safe)
    (family : b.toNat / 16 = 11)
    (enough : VM.units xs.length ≤ work.remaining.toNat)
    (head : cur.rest program = 0x15::sel::bs) :
    ∃ t u z p, safe p ∧ MoveAtWrite text domain s v w t u caller pc site owner start policy writer b z p xs ∧
      ReadStep v z m ∧ ExecutionState domain v z (caller 11) program count 0x1b4f0 bytes
        (bodyCost work (VM.units xs.length)) calls ((cur.afterId program).afterId program) fs := by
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
  obtain ⟨_, src, invoked, next, fields⟩ := linked.move.enter linked.image hit stack call.kind
    machine args.header args.above args.below args.wire args.input args.apart state.rom.toRodata
    (by omega)
  have same := invoked.target.trans (call.machine.trans step.call.machine)
  have scratch : v 2-writerDepth ≤ src 12 ∧ src 12+16 ≤ v 2 := by rw [invoked.out]; omega
  have input := state.operandInputs (depth := writerDepth) entry linked.constants
    (space.rom.imp (fun h => Nat.le_trans h (Nat.sub_le_sub_left
      (show writerDepth ≤ execStackDepth by decide) _)) And.left) writes same scratch
  rw [kind.before.ordinal entry] at input
  obtain ⟨p, back, bytes, clear, pointer⟩ := reads (writes.range.trans kind.range) same scratch
    linked.select access linked.image next invoked.args input
  have span := invoked.found linked.move.handler linked.move.entry.toLayout linked.image
    fields back bytes clear
  obtain ⟨_, _, changed, spills, charged⟩ := call.meter frame entry space state head p xs.length
  simp only [PolicyOp.Move.AtSpan, if_neg (Nat.not_lt.mpr enough)] at span
  obtain ⟨_, r, arg, atWriter⟩ := span
  have ptr := arg.machine.trans (call.machine.trans step.call.machine)
  exact ⟨t, r, _, p, pointer, ⟨frame.keep spills, arg, by omega, ptr, arg.dest.trans call.dst,
    _, atWriter⟩, fun k stack pos fee => (changed k stack pos fee).trans (kind k (by omega) pos),
    charged⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
