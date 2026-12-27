import ExecPolicyPackRead
import ExecPolicyWordRoute
import WalkExecAllBank
import WalkExecAllBaseSource
import WalkExecAllLiteralMemory
import WalkExecAllPairRead
import WalkExecAllWritePrepare

/-! Each conversion reads its selector from the original register
  file, banks and loop state. The format check leaves the machine
  at the conversion body with the next instruction's reader. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w : Registers}
  {a z : RAM} {lengths storage slots pos cursor : Nat} {b kind sel format : UInt8}
  {work : Work} {calls : UInt32} {rest : Bytes} {site : BatchId.Site} {sites : BaseSites}
  {byte policy slice product bank take reader writer cell : Nat}

def packArgs (kind sel format : UInt8) :=
  kind::sel::PolicyOp.Pack.following kind format []

theorem BaseHandler.packRead
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (packed : PackedCode e.text e.start byte policy slice product bank)
    (route : PolicyOp.Words.Route e.text e.bytes e.addr policy)
    (code : PolicyOp.Pack.ReadCode (loadLinked e.text 0) policy sites.operand sites.byte)
    (family : b.toNat/16 = 11) (tag : kind = 44 ∨ kind = 45 ∨ kind = 46)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      (packArgs kind sel format ++ rest) st s a z work calls cursor w) :
    match SourceOp.value st.registers st.banks k.ids.head? sel with
    | none => e.result none s
    | some xs =>
      if kind ≠ 44 ∧ 2 < format.toNat then e.result none s
      else ∃ t m u fuel i,
        WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner ∧
        t 2+112 = e.v 2 ∧ t 10 = e.v 10 ∧ t 12 = kind.toNat ∧ t 13 = b.toNat%16 ∧
        ReadStep e.v m a ∧
        WriteState e lengths storage k (pos+1+(packArgs kind sel format).length) rest
          (dispatchState st) m (Batch.unitCost work) (calls+1) cursor ∧
        PolicyOp.Active e.domain t u (e.start+357) m ∧
        PolicyOp.VerifyMachine e.domain t m (Batch.unitCost work) ∧
        PolicyOp.Pair.Span e.domain t m 16 i xs ∧ PolicyOp.Pair.Retained t i xs ∧
        (kind ≠ 44 → u 12 = format.toNat ∧ readLE m 1 (PolicyOp.base t+543) = format.toNat ∧
          format.toNat ≤ 2) ∧
        Link.AtPC e.text e.domain s fuel (policy+PolicyOp.Pack.offset kind) u m := by
  have shape : packArgs kind sel format ++ rest =
      kind::sel::PolicyOp.Pack.following kind format rest := by
    unfold packArgs PolicyOp.Pack.following
    split <;> rfl
  have target : PackedPolicy.target kind = 466 := by
    rcases tag with rfl | rfl | rfl <;> decide +kernel
  have which : 44 ≤ kind.toNat ∧ kind.toNat < 47 := by
    rcases tag with rfl | rfl | rfl <;> decide
  have entry := handler.ctrl.entry
  have start := paid
  rw [shape] at start
  obtain ⟨h, before, _, _, _, t, caller, call, state, input, hit⟩ :=
    start.enterPacked handler.origin packed entry handler.space family target (by decide) (by omega)
  have stack := handler.space.stack entry caller call
  have machine := call.verifyMachine entry caller state.budget
  have sp := call.top.trans caller.args.sp
  have rd := call.reader.trans caller.call.reader
  have ptr := call.machine.trans caller.call.machine
  have ordinal := (before.ordinal entry).trans (paid.before.walk.2.ordinal paid.before.idle)
  have := call.kind
  have := input.rom
  have := machine.above
  obtain ⟨_, u, active, next⟩ := route.enter handler.move.move.entry handler.move.image hit stack
    (by omega) (by omega) state.rom.toRodata (by rw [handler.origin]; omega)
  rw [PolicyOp.Words.start, if_neg (by omega), if_neg (by omega), if_neg (by omega)] at next
  have := input.above
  have := input.apart
  have := stack.top
  have initial : PolicyOp.Pair.Scratch t (PolicyOp.saved t h) h :=
    fun _ area _ => PolicyOp.saved.keep stack.room (by omega)
  rw [handler.origin] at state
  obtain ⟨m, scratch, result⟩ := code.run handler.move.move.reader
    handler.move.move.entry.toLayout handler.links.leaf next active call.kind machine
    input.header input.above input.below input.wire
    (input.input.keep (fun _ live => PolicyOp.saved.keep stack.room (by omega)))
    input.apart initial (x := SourceOp.value st.registers st.banks k.ids.head? sel)
    (paid.data.2.resolveSpan handler.ctrl handler.move handler.access handler.space handler.arena
      handler.gap handler.endPtr handler.rom before.control.range ordinal sp rd ptr state (by decide))
  have held := pairScratch sp rd scratch
  have read : ReadStep e.v m a := fun i area pos fee =>
    (held i (by omega) pos).trans (before i (by omega) pos fee)
  have reject (failed : PolicyOp.Answer e.text e.domain s t (e.start+357) m false) :
      e.result none s := by
    have code := handler.control
    have status := caller.packedPolicyStatus code.effect held.spills failed
    exact paid.before.reject ⟨_, read.range,
      (status.failed code.finish.status code.finish.image (by decide) (by decide)).free
        code.finish.status code.finish.exit code.finish.image⟩
  cases value : SourceOp.value st.registers st.banks k.ids.head? sel <;> rw [value] at result
  · exact reject result
  dsimp only at result ⊢
  split
  · rw [if_pos (by assumption)] at result
    exact reject result
  rw [if_neg (by assumption)] at result
  obtain ⟨fuel, r, i, live, budget, tail, span, kept, valid, endPC⟩ := result
  refine ⟨t, m, r, fuel, i, caller.keep held.spills, sp, ptr, call.kind, call.dst, read, ?_,
    live, budget, span, kept, valid, endPC⟩
  have old := paid.op.state
  rw [Scope.afterByte paid.before.head] at old
  have step : ReadStep e.v m z := by
    intro i area pos fee
    exact (read i area pos fee).trans (paid.writes i (by omega) pos fee).symm
  have free : bodyCost (Batch.unitCost work) 0 = Batch.unitCost work := by simp [bodyCost]
  have exec := readArgs (args := packArgs kind sel format) (rest := rest) old entry
    handler.origin handler.space step (state.budget.keep (fun i lo _ => held.field entry i lo))
  have position := tail.pos
  rw [rd, show e.v 2+10088+16 = e.v 2+10104 by omega] at position
  have ready := paid.writeState (args := packArgs kind sel format) (rest := rest) entry
    handler.space handler.arena (Nat.zero_le _) read (by
      rw [free]
      apply exec
      rw [position]
      unfold Scope.reader packArgs PolicyOp.Pack.following
      split <;> simp <;> omega)
  rw [free] at ready
  exact ready

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
