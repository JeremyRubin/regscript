import WalkExecUnaryInvoke
import WalkExecAllBaseSource
import WalkExecAllLiteralMemory
import WalkExecAllAluReady

/-! Enter the unary kernel with the local selector and format, leaving
the physical program reader after exactly the bytes in the instruction. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t : Registers}
  {a z h m : RAM} {lengths storage slots pos cursor : Nat} {b tag sel op fmt : UInt8}
  {work : Work} {calls : UInt32} {args tail rest : Bytes} {site : BatchId.Site} {sites : BaseSites}
  {byte policy take reader writer cell : Nat} {effects : ReleaseControl.Effects State}
  {defs : List Routine}

theorem localPolicyStatus {ok : Bool}
    (caller : WalkCaller e.domain e.v w t e.caller e.pc h e.site e.owner)
    (control : EffectCode e.text e.bytes e.addr e.start policy)
    (code : Unary.Linked e.text e.bytes e.addr e.start byte policy)
    (spills : WalkSpills e.v m h)
    (answer : PolicyOp.Answer e.text e.domain s t (e.start+595) m ok) :
    AtStatus e.text e.domain s e.v e.caller e.pc m e.site e.owner (stepStatus ok.toNat) := by
  obtain ⟨_, _, kept, value, done⟩ := answer
  rw [← value]
  exact (caller.keep spills).policyReturn control code.short.back kept done

theorem localResume
    (caller : WalkCaller e.domain e.v w t e.caller e.pc h e.site e.owner)
    (control : EffectCode e.text e.bytes e.addr e.start policy)
    (code : Unary.Linked e.text e.bytes e.addr e.start byte policy)
    (call : Unary.Call e.domain w t (e.site+216) e.start b op sel fmt h)
    (spills : WalkSpills e.v m h) :
    PolicyResume e t (e.start+595) b op m := by
  have := call.top.trans caller.args.sp
  exact ⟨by omega,call.machine.trans caller.call.machine,call.opCode,call.dst,
    fun out held _ => localPolicyStatus (caller.keep spills) control code held out⟩

theorem afterUnary
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc h e.site e.owner)
    (call : Unary.Call e.domain w t (e.site+216) e.start b op sel fmt h)
    (writes : VisitWrites e.v h z)
    (state : ExecutionState e.domain e.v h (e.caller 11) e.program e.dir.routines.length e.addr e.bytes
      work calls (k.reader e.activation e.dir pos rest) e.activation.stack)
    (scratch : PolicyOp.Pair.Scratch t m h) :
    WalkSpills e.v m h ∧ ReadStep e.v m z ∧
    ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length e.addr e.bytes
      work calls (k.reader e.activation e.dir pos rest) e.activation.stack := by
  have := call.top.trans caller.args.sp
  have := call.reader
  have entry := handler.ctrl.entry
  have := entry.top
  have := entry.high
  have := entry.machine
  have keep (i : Nat) (away : i < t 2-640 ∨ t 2+48 ≤ i) : m i = h i :=
    scratch i (by unfold PolicyOp.base; omega) (by omega)
  have read : ReadStep e.v m h := fun i area _ _ => keep i (by omega)
  refine ⟨fun i hi => keep i (by omega),
    fun i area cur fee => (read i area cur fee).trans (writes i (by omega) cur), ?_⟩
  apply readArgs (args := []) state entry handler.origin handler.space read
  · exact state.budget.keep fun i lo _ => keep i (by omega)
  exact (read_same _ _ fun i lo _ => keep i (by omega)).trans state.driver.current.position

def UnaryEntry (e : Main) (policy : Nat) (k : Scope) (pos : Nat) (b op sel fmt : UInt8)
    (rest : Bytes) (s : Cpu) (z : RAM) (work : Work) (calls : UInt32) (w : Registers) :=
  ∃ t h fuel, WalkCaller e.domain e.v w t e.caller e.pc h e.site e.owner ∧
    Unary.Call e.domain w t (e.site+216) e.start b op sel fmt h ∧
    VisitWrites e.v h z ∧
    ExecutionState e.domain e.v h (e.caller 11) e.program e.dir.routines.length e.addr e.bytes
      work calls (k.reader e.activation e.dir pos rest) e.activation.stack ∧
    Link.AtPC e.text e.domain s fuel policy t h

theorem BaseHandler.unaryEntry
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : Unary.Linked e.text e.bytes e.addr e.start byte policy)
    (family : b.toNat/16 = 13) (high : 80 ≤ tag.toNat) (width : Unary.Width tag tail)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      ((tag::tail) ++ rest) st s a z work calls cursor w) :
    (Unary.Valid tag tail ∧ UnaryEntry e policy k (pos+1+(tag::tail).length) b
      (Unary.kind tag) (Unary.selector tag tail) (Unary.format tag) rest s z
      (Batch.unitCost work) (calls+1) w) ∨
    (¬ Unary.Valid tag tail ∧ e.result none s) := by
  have entry := handler.ctrl.entry
  have step := paid.op
  obtain ⟨header, tailEq⟩ := Scope.readByte paid.before.head
  rw [header] at step
  obtain ⟨abi, input⟩ := step.call.active step.args entry step.state.driver
  rw [tailEq] at input
  have room : (b::tag::(tail ++ rest)).length ≤
      (k.reader e.activation e.dir (pos+1) ((tag::tail) ++ rest)).len := by
    simp only [Scope.reader,List.length_cons,List.length_append]
    omega
  have first := code.scan.peek code.leaf.toImage family step.hit abi input room
  have read := code.scan.consume code.leaf.toImage first abi input room (by omega)
  have := step.args.sp
  have := step.call.reader
  rcases code.select read abi step.call.execute high width with ⟨ok, n, u, m, live, same,
      data, row, field, dst, machine, hit⟩ | ⟨bad, _, _, m, live, same, zero, hit⟩
  · have writes : VisitWrites e.v m z := fun i lo hi => same i (by omega) (by omega)
    have := live.top
    have := handler.space.rom
    have := handler.origin
    have := handler.rom
    have rom := code.table (step.state.rom.keep
      (fun i lo hi => writes i (by omega) (by omega))).toRodata
    obtain ⟨_, t, h, next, call, remaining, delta⟩ :=
      code.invoke hit live abi rom (by omega) data same high row field dst machine
    have after : VisitWrites e.v h z := fun i lo hi => delta i (by omega) (by omega)
    have outer := step.frame.keepSpills (a := h) (fun i lo hi => after i (by omega) (by omega))
    refine .inl ⟨ok,t,h,_,⟨step.args,step.call,outer,call.toFrame⟩,call,after,?_,next⟩
    have change : ReadStep e.v h z := fun i lo hi _ => after i (by omega) hi
    apply readArgs (args := tag::tail) step.state entry handler.origin handler.space change
    · have := entry.top
      have := entry.high
      have := entry.machine
      exact step.state.budget.keep fun i lo hi => after i (by omega) (by omega)
    have advance := remaining.pos
    rw [step.call.reader, show e.v 2+10088+16 = e.v 2+10104 by omega] at advance
    rw [advance]
    simp only [Scope.reader, List.length_append, List.length_cons]
    omega
  have writes : VisitWrites e.v m z := fun i lo hi => same i (by omega) (by omega)
  have result := handler.control.effect.exit.packed hit live
  rw [zero] at result
  have status := step.status (fun i lo _ => writes i (by omega) (by omega)) result
  have ctrl := handler.control
  exact .inr ⟨bad,paid.before.reject ⟨m,writes.range.trans paid.writes.control.range,
    (status.failed ctrl.finish.status ctrl.finish.image (by decide) (by decide)).free
      ctrl.finish.status ctrl.finish.exit ctrl.finish.image⟩⟩

theorem unaryInputs
    (call : Unary.Call e.domain w t (e.site+216) e.start b op sel fmt h)
    (saved : WalkCaller e.domain e.v w t e.caller e.pc h e.site e.owner)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (budget : ExecBudget e.v h work calls) :
    PolicyOp.Stack e.domain t (e.start+595) ∧ PolicyOp.VerifyMachine e.domain t h work ∧
    PolicyInputs e.domain t h (t 2+16) 2 e.bytes.length [sel,fmt] := by
  have := entry.top
  have := entry.high
  have := entry.machine
  have := entry.room
  have := call.top.trans saved.args.sp
  have := call.reader
  have machine := call.machine.trans saved.call.machine
  have := space.room
  have := space.rom
  refine ⟨⟨call.fits, call.linkPC, by omega, ?_⟩, ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩,
    ⟨?_, by omega, by omega, ?_, call.localInput, .inr (by omega), ?_⟩⟩
  · intro i lo hi
    unfold PolicyOp.base at lo hi
    exact entry.stack i (by omega) (by omega)
  · exact fun i lo hi => entry.mapped i (by omega) (by omega)
  · rw [machine, budget.pool]
    unfold poolBase
    omega
  · rw [machine]; exact budget.spent
  · rw [machine]; exact budget.balance
  · exact fun i lo hi => entry.stack i (by omega) (by omega)
  · exact fun i lo hi => entry.stack i (by omega) (by omega)
  unfold PolicyOp.base
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
