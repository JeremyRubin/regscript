import PolicyDataPush
import WalkExecAllBorrow
import WalkExecAllMoveShort

/-! For any available MOVE source, a funded destination 15 reaches
  deque_push with the value borrowed by rs_source. The selector has
  been consumed and the source-dependent fee is already in RAM. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge ReleaseBatch

variable {domain : Nat → Prop} {s : Cpu} {v w caller : Registers} {m : RAM}
  {text bytes : List Nat} {pc site start byte policy owner count workspace width : Nat}
  {operand source writer cell push : Nat} {program bs xs : Bytes} {b sel : UInt8} {work : Work}
  {calls : UInt32} {cur : Suspended} {fs : List Suspended}
  {safe : Nat → Prop}

structure MoveAtPush (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (v w t u caller : Registers) (pc site owner start policy push : Nat)
    (m : RAM) (ptr : Nat) (xs : Bytes) : Prop where
  outer : WalkCaller domain v w t caller pc m site owner
  inner : PolicyOp.Frame domain t u (start+538) m
  stack : t 2+80 = v 2
  args : PushOp.Args u (policy+843) (poolBase v) ptr xs.length 0 false
  value : SourceOp.Borrow domain m ptr xs
  hit : ∃ fuel, Link.AtPC text domain s fuel push u m

theorem Instruction.pushMove
    (step : Instruction text domain s v w caller pc m site start owner program count 0x1b078 bytes
      work calls cur fs b (0x15::sel::bs))
    (move : MoveCode text start byte policy)
    (linked : PolicyOp.Move.Linked text bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked text 0) source)
    (route : PushOp.Route (loadLinked text 0) writer push)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v (caller 11) program.length bytes.length workspace width)
    (reads : Replay.ReadsPointer text domain v m sel xs safe)
    (family : b.toNat / 16 = 11) (dest : b.toNat % 16 = 15)
    (enough : VM.units xs.length ≤ work.remaining.toNat)
    (head : cur.rest program = 0x15::sel::bs) :
    ∃ t u z p, safe p ∧ MoveAtPush text domain s v w t u caller pc site owner start policy push z p xs ∧
      ReadStep v z m ∧ ExecutionState domain v z (caller 11) program count 0x1b078 bytes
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
  have input := state.operandInputs entry linked.constants (by omega) writes same scratch
  rw [kind.before.ordinal entry] at input
  obtain ⟨p, back, bytes, clear, pointer⟩ := reads (writes.range.trans kind.range) same scratch
    linked.select access linked.image next invoked.args input
  have span := invoked.found linked.move.handler linked.move.entry.toLayout linked.image
    fields back bytes clear
  obtain ⟨_, _, changed, spills, charged⟩ := call.meter frame entry space state head p xs.length
  simp only [PolicyOp.Move.AtSpan, if_neg (Nat.not_lt.mpr enough)] at span
  obtain ⟨_, r, arg, atWriter⟩ := span
  have ptr := arg.machine.trans (call.machine.trans step.call.machine)
  have baseEq := ptr.trans entry.machine
  have := entry.room
  obtain ⟨u, kept, target, out⟩ := route.run (pool := poolBase v) linked.store.route linked.image atWriter arg.link
    (arg.dest.trans (call.dst.trans dest)) (by omega)
    (fun i lo hi => entry.mapped i (by omega) (by omega))
    (by rw [ptr]; exact charged.budget.pool)
    (by unfold poolBase; omega)
  rw [arg.ptr, arg.len] at target
  refine ⟨t, u, _, p, pointer, ?_, fun k stack pos fee =>
    (changed k stack pos fee).trans (kind k (by omega) pos), charged⟩
  exact ⟨frame.keep spills, arg.toFrame.keep kept (fun _ _ _ => rfl), by omega, target,
    arg.value, _, out⟩

theorem MoveAtPush.returned {back : Cpu} {t u : Registers} {p : Nat} {a : RAM} {ok : Bool}
    (atPush : MoveAtPush text domain s v w t u caller pc site owner start policy push m p xs)
    (code : EffectCode text bytes 0x1b078 start policy)
    (linked : PolicyOp.Move.Linked text bytes policy operand source writer cell)
    (result : Batch.CallResult text domain back u (policy+843) a ok)
    (spills : WalkSpills v a m)
    (inner : ∀ k, PolicyOp.base t+576 ≤ k → k < t 2 → a k = m k) :
    AtStatus text domain back v caller pc a site owner (stepStatus ok.toNat) := by
  obtain ⟨_, _, kept, value, hit⟩ := result
  apply atPush.outer.verifyStatus code spills
  exact linked.move.handler.finish linked.move.entry.toLayout linked.image hit
    (atPush.inner.keep kept inner) value

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
