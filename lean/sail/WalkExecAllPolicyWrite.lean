import WalkExecAllPairWrite
import PolicyDataLiteral

/-! The policy frame reserves a 520-byte buffer for byte operations.
  Numeric operations use its first eight bytes. The writer returns
  to policy + 843 with the reader and the walker's spills intact. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t : Registers}
  {a z h m : RAM} {lengths storage pos cursor : Nat} {b kind : UInt8}
  {work : Work} {calls : UInt32} {policy operand source writer cell : Nat}
  {take reader : Nat} {site : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem Paid.policyReject {wire : Bytes}
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b wire
      st s a z work calls cursor w)
    (code : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader)
    (saved : WalkCaller e.domain e.v w t e.caller e.pc h e.site e.owner)
    (spills : WalkSpills e.v m h) (read : ReadStep e.v m z)
    (answer : PolicyOp.Answer e.text e.domain s t (e.start+538) m false) :
    e.result none s := by
  have status := saved.verifyStatus code.effect spills answer
  have failed := (status.failed code.finish.status code.finish.image (by decide) (by decide)).free
    code.finish.status code.finish.exit code.finish.image
  exact paid.before.reject ⟨_, read.range.trans paid.writes.control.range, failed⟩

theorem Paid.policyWrite {args rest out : Bytes} {cost : Nat}
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (args ++ rest)
      st s a z work calls cursor w)
    (origin : e.addr = 0x1b078)
    (code : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (move : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (write : ValueWriter e lengths storage effects defs writer)
    (saved : WalkCaller e.domain e.v w t e.caller e.pc h e.site e.owner)
    (call : PackedCall e.domain w t (e.site+214) (e.start+538) b kind h)
    (kept : WalkSpills e.v m h) (changed : ReadStep e.v m z)
    (charged : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes (bodyCost (Batch.unitCost work) cost) (calls+1)
      (k.reader e.activation e.dir (pos+1+args.length) rest) e.activation.stack)
    (fits : out.length ≤ 520) (enough : cost ≤ (dispatchState st).remaining)
    (result : ∃ n u r, PolicyOp.Move.Write e.domain t u (e.start+538) policy r
        (PolicyOp.base t+16) out ∧ (∀ i, u i < 2^64) ∧
        (∀ i, i < PolicyOp.base t+16 ∨ PolicyOp.base t+536 ≤ i → r i = m i) ∧
        Link.AtPC e.text e.domain s n writer u r) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (writeValue {dispatchState st with remaining := (dispatchState st).remaining-cost} b out)
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+args.length) rest) := by
  obtain ⟨_, u, r, arg, regs, same, entered⟩ := result
  have := arg.stack.top
  have := call.top.trans saved.args.sp
  have := arg.sp
  have written : ReadStep e.v r m := fun i stack _ _ => same i (by omega)
  have abi : WriteCall e s u r writer (policy+843) (b.toNat%16) (PolicyOp.base t+16) out :=
    ⟨regs, arg.link, arg.machine.trans (call.machine.trans saved.call.machine),
      arg.dest.trans call.dst, arg.ptr, arg.len, arg.value, _, entered⟩
  refine write (args := args) (rest := rest) paid abi (written.trans changed) ?_
    ⟨by omega, by omega⟩ ?_ fits enough ?_
  · have := entry.top
    have := entry.high
    have := entry.machine
    apply readArgs (args := []) charged entry origin space written
    · exact charged.budget.keep fun i lo hi => same i (by omega)
    exact (read_same _ _ fun i lo hi => same i (by omega)).trans charged.driver.current.position
  · exact fun _ => .inl ⟨by omega, by omega⟩
  intro back mem ok result spills low
  obtain ⟨_, _, preserved, value, next⟩ := result
  apply (saved.keep kept).verifyStatus code.effect
    (fun i live => (spills i live).trans (same i (by omega)))
  exact move.move.handler.finish move.move.entry.toLayout move.image next
    (arg.toFrame.keep preserved (fun i lo hi => low i (by omega) (by omega))) value

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
