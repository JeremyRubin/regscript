import ExecPolicyUnary
import ExecPolicyPutBool
import WalkExecAllWriteCall
import WalkExecAllLiteralMemory
import WalkExecVerifySource

/-! NOT submits its eight-byte result from the
  put_bool stack. The nested return resumes the enclosing policy
  and walk frames, including when a push rejects the word. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge

variable {e : Main} {k : Scope} {pos policy putBool take reader writer : Nat}
  {l : BatchId.Site} {b kind : UInt8} {rest : Bytes} {bit : Bool}
  {s : Cpu} {w t : Registers} {z m : RAM} {work : Work} {calls : UInt32}

theorem unaryWrite
    (put : PolicyOp.Unary.AtPut e.text e.domain s t (e.start+538) policy putBool m bit)
    (saved : WalkCaller e.domain e.v w t e.caller e.pc z e.site e.owner)
    (call : PackedCall e.domain w t (e.site+214) (e.start+538) b kind z)
    (spills : WalkSpills e.v m z)
    (state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes work calls (k.reader e.activation e.dir pos rest) e.activation.stack)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (origin : e.addr = 0x1b078)
    (control : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (unary : PolicyOp.Unary.Code (loadLinked e.text 0) policy putBool)
    (code : PolicyOp.PutBool.Code (loadLinked e.text 0) putBool writer) :
    ∃ a u, ReadStep e.v a m ∧
      ExecutionState e.domain e.v a (e.caller 11) e.program e.dir.routines.length
        e.addr e.bytes work calls (k.reader e.activation e.dir pos rest) e.activation.stack ∧
      WriteCall e s u a writer (putBool+21) (b.toNat%16) (u 2+16) (ReleaseWords.predicate bit) ∧
      u 2+(80+624+32) = e.v 2 ∧ WriteReturn e u a (putBool+21) := by
  obtain ⟨_, v, frame, hit⟩ := put
  have machine := frame.machine.trans (call.machine.trans saved.call.machine)
  have := frame.sp
  have := frame.stack.top
  have := call.top
  have := saved.args.sp
  have := entry.top
  have := entry.high
  have := entry.room
  have := entry.machine
  have := space.room
  have room : 32 ≤ v 2 := by omega
  have top : PolicyOp.PutBool.base v+32 = v 2 := Nat.sub_add_cancel room
  have stack : Mapped e.domain 32 (PolicyOp.PutBool.base v) :=
    fun i lo hi => space.mapped i (by omega) (by omega)
  have packed : readLE m 8 (v 10+352) ≠ 0 := by
    rw [machine, state.budget.pool]
    unfold poolBase
    omega
  obtain ⟨u, arg⟩ := code.call control.finish.image hit frame.fits frame.link room stack
    (by omega) (by omega) (fun i lo hi => entry.mapped i (by omega) (by omega)) packed frame.value
  let a := PolicyOp.PutBool.saved v m bit
  have sp := arg.sp
  have writes : ReadStep e.v a m :=
    fun i out _ _ => PolicyOp.PutBool.saved.keep room (by omega)
  refine ⟨a, u, writes, ?_, ⟨arg.fits, arg.ret, arg.machine.trans machine, arg.dst.trans
    (frame.dest.trans call.dst), by rw [sp]; exact arg.ptr, ?_, ?_, arg.hit⟩, by omega, ?_⟩
  · apply readArgs (args := []) state entry origin space writes
    · exact state.budget.keep fun i lo hi => PolicyOp.PutBool.saved.keep room (by omega)
    exact (read_same _ _ fun _ lo hi => PolicyOp.PutBool.saved.keep room (by omega)).trans
      state.driver.current.position
  · cases bit <;> exact arg.len
  · rw [sp]
    exact PolicyOp.PutBool.saved.value room (frame.fits 2) stack
  intro back r ok result same low
  have outer : WalkSpills e.v a m :=
    fun i live => PolicyOp.PutBool.saved.keep room (by omega)
  apply (saved.keep spills).verifyStatus control.effect (fun i live => (same i live).trans (outer i live))
  apply frame.resume unary control.reserve.entry.toLayout control.finish.image
    (arg.resume code control.finish.image result (fun i lo hi => low i lo (by omega)))
  exact fun i lo hi => (low i (by omega) (by omega)).trans (PolicyOp.PutBool.saved.keep room (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
