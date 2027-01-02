import WalkExecSchnorrCall
import WalkExecAllSchnorrRead

/-! The compact call advances only the two-byte program operand. Its
policy reader and its return address both live inside the walker. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t : Registers}
  {a z h : RAM} {lengths storage slots pos cursor : Nat} {x y : UInt8}
  {work : Work} {calls : UInt32} {rest : Bytes} {site : BatchId.Site} {sites : BaseSites}
  {byte policy take reader writer cell : Nat}

structure ShortCode (text : List Nat) (start byte policy : Nat) : Prop where
  code : ShortSignature.Code (loadLinked text 0) start policy
  read : Effect.Schnorr (loadLinked text 0) start byte
  leaf : Link.Leaf text byte rsByteBytes

theorem BaseHandler.shortEntry
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (short : ShortCode e.text e.start byte policy)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos 0x54 (x::y::rest)
      st s a z work calls cursor w) :
    ∃ t h fuel, SchnorrReturn e t (e.start+595) (0xb0+x/16) h ∧
      ShortSignature.Call e.domain w t (e.site+216) e.start x y h ∧
      VisitWrites e.v h z ∧
      ExecutionState e.domain e.v h (e.caller 11) e.program e.dir.routines.length e.addr e.bytes
        (Batch.unitCost work) (calls+1) (k.reader e.activation e.dir (pos+3) rest)
        e.activation.stack ∧
      Link.AtPC e.text e.domain s fuel policy t h := by
  have entry := handler.ctrl.entry
  have step := paid.op
  obtain ⟨header, tail⟩ := Scope.readByte paid.before.head
  rw [header] at step
  obtain ⟨abi, input⟩ := step.call.active step.args entry step.state.driver
  rw [tail] at input
  obtain ⟨_, _, saved, regs, hit⟩ :=
    step.effectHeader handler.control.layout (by unfold Effect.handles; decide +kernel)
  obtain ⟨_, t, h, next, call, data, same⟩ :=
    short.code.enter short.read short.leaf hit saved.inner abi input regs.reader regs.machine regs.mode
  have := step.args.sp
  have := step.call.reader
  have writes : VisitWrites e.v h z := fun i lo hi => same i (by omega) (by omega)
  have outer := step.frame.keepSpills (a := h) (fun i lo hi => writes i (by omega) (by omega))
  have caller : WalkCaller e.domain e.v w t e.caller e.pc h e.site e.owner :=
    ⟨step.args, step.call, outer, call.toFrame⟩
  refine ⟨t, h, _, ⟨call.top.trans step.args.sp, call.machine.trans step.call.machine,
    call.dst, ?_⟩, call, writes, ?_, next⟩
  · intro back m ok held answer
    obtain ⟨_, _, kept, value, done⟩ := answer
    rw [← value]
    exact (caller.keep held).policyReturn handler.control.effect short.code.back kept done
  have read : ReadStep e.v h z := fun i lo hi _ => writes i (by omega) hi
  apply readArgs (args := [x,y]) step.state entry handler.origin handler.space read
  · have := entry.top
    have := entry.high
    have := entry.machine
    exact step.state.budget.keep fun i lo hi => writes i (by omega) (by omega)
  have advance := data.pos
  rw [step.call.reader, show e.v 2+10088+16 = e.v 2+10104 by omega] at advance
  rw [advance]
  simp only [Scope.reader, List.length_cons, List.length_nil]
  omega

theorem shortInputs (call : ShortSignature.Call e.domain w t (e.site+216) e.start x y h)
    (frame : SchnorrReturn e t (e.start+595) (0xb0+x/16) h)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (budget : ExecBudget e.v h work calls) :
    PolicyOp.Stack e.domain t (e.start+595) ∧ PolicyOp.VerifyMachine e.domain t h work ∧
    PolicyInputs e.domain t h (t 2+16) 3 e.bytes.length [x%16,y/16,y%16] := by
  have := entry.top
  have := entry.high
  have := entry.machine
  have := entry.room
  have := frame.top
  have := call.reader
  have := frame.machine
  have := space.room
  have := space.rom
  refine ⟨⟨call.fits, call.linkPC, by omega, ?_⟩, ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩,
    ⟨?_, by omega, by omega, ?_, call.localInput, .inr (by omega), ?_⟩⟩
  · intro i lo hi
    unfold PolicyOp.base at lo hi
    exact entry.stack i (by omega) (by omega)
  · exact fun i lo hi => entry.mapped i (by omega) (by omega)
  · rw [frame.machine, budget.pool]
    unfold poolBase
    omega
  · rw [frame.machine]; exact budget.spent
  · rw [frame.machine]; exact budget.balance
  · exact fun i lo hi => entry.stack i (by omega) (by omega)
  · exact fun i lo hi => entry.stack i (by omega) (by omega)
  unfold PolicyOp.base
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
