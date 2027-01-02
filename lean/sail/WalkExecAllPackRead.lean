import ExecPolicyPackRead
import ExecPolicyWordRoute
import WalkExecAllUnaryEntry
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
  {work : Work} {calls : UInt32} {args rest : Bytes} {site : BatchId.Site} {sites : BaseSites}
  {byte policy take reader writer cell : Nat}

theorem BaseHandler.packRead
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (unary : Unary.Linked e.text e.bytes e.addr e.start byte policy)
    (route : PolicyOp.Words.Route e.text e.bytes e.addr policy)
    (code : PolicyOp.Pack.ReadCode (loadLinked e.text 0) policy sites.operand sites.byte)
    (tag : kind = 44 ∨ kind = 45 ∨ kind = 46)
    (entered : UnaryEntry e policy k (pos+1+args.length) b kind sel format rest s z
      (Batch.unitCost work) (calls+1) w)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      (args ++ rest) st s a z work calls cursor w) :
    match SourceOp.value st.registers st.banks k.ids.head? sel with
    | none => e.result none s
    | some xs =>
      if kind ≠ 44 ∧ 2 < format.toNat then e.result none s
      else ∃ t m u fuel i,
        WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner ∧
        t 2+112 = e.v 2 ∧ t 10 = e.v 10 ∧ t 12 = kind.toNat ∧ t 13 = b.toNat%16 ∧
        ReadStep e.v m a ∧
        WriteState e lengths storage k (pos+1+args.length) rest
          (dispatchState st) m (Batch.unitCost work) (calls+1) cursor ∧
        PolicyOp.Active e.domain t u (e.start+595) m ∧
        PolicyOp.VerifyMachine e.domain t m (Batch.unitCost work) ∧
        PolicyOp.Pair.Span e.domain t m 16 i xs ∧ PolicyOp.Pair.Retained t i xs ∧
        (kind ≠ 44 → u 12 = format.toNat ∧ readLE m 1 (PolicyOp.base t+544) = format.toNat ∧
          format.toNat ≤ 2) ∧
        Link.AtPC e.text e.domain s fuel (policy+PolicyOp.Pack.offset kind) u m := by
  have which : 44 ≤ kind.toNat ∧ kind.toNat < 47 := by
    rcases tag with rfl | rfl | rfl <;> decide
  have entry := handler.ctrl.entry
  obtain ⟨t, h, _, caller, call, writes, current, hit⟩ := entered
  obtain ⟨stack, machine, input⟩ := unaryInputs call caller entry handler.space current.budget
  have before := writes.before.trans paid.writes
  have state := current
  have sp := call.top.trans caller.args.sp
  have rd := call.reader
  have ptr := call.machine.trans caller.call.machine
  have ordinal := (before.ordinal entry).trans (paid.before.walk.2.ordinal paid.before.idle)
  have := call.opCode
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
  let tail := if kind = 44 then [format] else []
  have same : PolicyOp.Pack.following kind format tail = [format] := by
    unfold PolicyOp.Pack.following tail
    by_cases h : kind = 44 <;> simp [h]
  have source := input.input
  rw [← same] at source
  obtain ⟨m, scratch, result⟩ := code.run handler.move.move.reader
    handler.move.move.entry.toLayout handler.links.leaf next active call.opCode machine
    input.header input.above input.below input.wire
    (source.keep (fun _ live => PolicyOp.saved.keep stack.room (by omega)))
    input.apart initial (x := SourceOp.value st.registers st.banks k.ids.head? sel)
    (paid.data.2.resolveSpanWith handler.ctrl handler.move handler.access handler.space handler.arena
      handler.gap handler.endPtr handler.rom before.control.range ordinal (by omega) (.inr (by omega)) ptr state (by decide))
  obtain ⟨spills,step,updated⟩ := afterUnary handler caller call writes current scratch
  have read : ReadStep e.v m a := fun i area pos fee =>
    (step i area pos fee).trans (paid.writes i (by omega) pos fee)
  have reject (failed : PolicyOp.Answer e.text e.domain s t (e.start+595) m false) :
      e.result none s := by
    have code := handler.control
    have status := localPolicyStatus caller code.effect unary spills failed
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
  obtain ⟨fuel, r, i, live, budget, _, span, kept, valid, endPC⟩ := result
  refine ⟨t, m, r, fuel, i, caller.keep spills, sp, ptr, call.opCode, call.dst, read, ?_,
    live, budget, span, kept, valid, endPC⟩
  have free : bodyCost (Batch.unitCost work) 0 = Batch.unitCost work := by simp [bodyCost]
  have ready := paid.writeState (args := args) (rest := rest) entry
    handler.space handler.arena (Nat.zero_le _) read (by rw [free]; exact updated)
  rw [free] at ready
  exact ready


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
