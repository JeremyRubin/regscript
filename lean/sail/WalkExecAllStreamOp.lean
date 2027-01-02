import WalkExecAllBank
import WalkExecAllReadMemory
import ExecPolicyWordRoute

/-! Enter a witness operation with its program reader already at
  the next instruction and the witness cursor still at its old offset. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor ptr fuel pc cost : Nat}
  {b hi lo off sel : UInt8} {work : Work} {calls : UInt32} {args rest xs : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

/-- A policy call that has consumed only its kind. The dispatch
    debit is already recorded. There are no program operands to read. -/
structure StreamOp (e : Main) (lengths storage : Nat) (k : Scope) (pos : Nat)
    (b kind : UInt8) (rest : Bytes) (st : State) (a : RAM)
    (work : Work) (calls : UInt32) (cursor : Nat) (w t : Registers) (m : RAM) : Prop where
  caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner
  sp : t 2+112 = e.v 2
  machine : t 10 = e.v 10
  op : t 12 = kind.toNat
  dst : t 13 = b.toNat%16
  read : ReadStep e.v m a
  ready : WriteState e lengths storage k (pos+2) rest (dispatchState st) m
    (Batch.unitCost work) (calls+1) cursor

variable {kind : UInt8} {byte slice product bank : Nat}

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

theorem BaseHandler.streamOp
    (packed : PackedCode e.text e.start byte policy slice product bank)
    (route : PolicyOp.Words.Route e.text e.bytes e.addr policy)
    (family : b.toNat/16 = 11) (tag : kind = 1 ∨ kind = 42 ∨ kind = 43)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (kind::rest)
      st s a z work calls cursor w) :
    ∃ t m u fuel, StreamOp e lengths storage k pos b kind rest st a work calls cursor w t m ∧
      PolicyOp.Active e.domain t u (e.start+688) m ∧
      PolicyOp.VerifyMachine e.domain t m (Batch.unitCost work) ∧
      Link.AtPC e.text e.domain s fuel (policy+PolicyOp.Words.start kind.toNat) u m := by
  have target : PackedPolicy.target kind = 621 := by
    rcases tag with rfl | rfl | rfl <;> decide +kernel
  have which : kind.toNat = 1 ∨ 42 ≤ kind.toNat ∧ kind.toNat < 47 := by
    rcases tag with rfl | rfl | rfl <;> decide
  have entry := handler.ctrl.entry
  obtain ⟨h, before, _, _, _, t, caller, call, state, input, hit⟩ :=
    paid.enterPacked handler.origin packed entry handler.space family target (by decide) (by omega)
      (overlong_other (by rcases tag with rfl | rfl | rfl <;> decide) _)
  have stack := handler.space.stack entry caller call
  have machine := call.verifyMachine entry caller state.budget
  have := call.kind
  have := input.rom
  have := machine.above
  obtain ⟨_, u, active, next⟩ := route.enter handler.move.move.entry handler.move.image hit stack
    (by omega) (by omega) state.rom.toRodata (by rw [handler.origin]; omega)
  rw [call.kind] at next
  let m := PolicyOp.saved t h
  have := stack.top
  have := call.top.trans caller.args.sp
  have same (i : Nat) (area : i < e.v 2-writerDepth ∨ e.v 2 ≤ i) : m i = h i :=
    PolicyOp.saved.keep stack.room (by omega)
  have spills : WalkSpills e.v m h := fun i live => PolicyOp.saved.keep stack.room (by omega)
  have read : ReadStep e.v m a := fun i area pos fee =>
    (same i area).trans (before i (by omega) pos fee)
  have free : bodyCost (Batch.unitCost work) 0 = Batch.unitCost work := by simp [bodyCost]
  have old := paid.writeState (args := [kind]) (rest := rest) entry handler.space handler.arena
    (Nat.zero_le _) (fun i area pos fee => before i (by omega) pos fee) (by rw [free]; exact state)
  rw [free] at old
  have ready := old.scratch entry handler.space handler.arena handler.origin same
  exact ⟨t, m, u, _, ⟨caller.keep spills, call.top.trans caller.args.sp,
    call.machine.trans caller.call.machine, call.kind, call.dst, read, ready⟩, active,
    machine.keep (fun i lo _ => PolicyOp.saved.keep stack.room (by omega)), next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
