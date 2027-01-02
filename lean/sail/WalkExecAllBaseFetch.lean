import WalkExecAllBaseOperand
import ExecJoinBitsReadCode

/-! Both JOIN_BITS lookups use the post-instruction cursor. Only the
  current source descriptor may change, preserving even aliased inputs. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u : Registers}
  {m : RAM} {lengths storage slots pos cursor fuel ret offset : Nat}
  {b l r shift sel : UInt8} {work : Work} {calls : UInt32} {rest : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites} {site : BatchId.Site}

theorem BaseHandler.fetchJoin
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (abi : BaseArgs e.v t e.start b)
    (active : BaseOp.Writer e.domain t u (e.start+273) m)
    (fields : BaseOp.JoinFields u l r shift)
    (target : u 10 = t 10) (out : u 12 = BaseOp.base t+offset) (room : offset+16 ≤ 1584)
    (input : SourceOp.Args u ret sel)
    (hit : Link.AtPC e.text e.domain s fuel sites.source u m) :
    let value := SourceOp.value st.registers st.banks k.ids.head? sel
    ∃ a v n, (∀ i, i < BaseOp.base t+offset ∨ BaseOp.base t+offset+16 ≤ i → a i = m i) ∧
      WriteState e lengths storage k pos rest st a work calls cursor ∧
      WalkCaller e.domain e.v w t e.caller e.pc a e.site e.owner ∧
      BaseOp.Writer e.domain t v (e.start+273) a ∧ BaseOp.JoinFields v l r shift ∧
      v 10 = value.isSome.toNat ∧ Link.AtPC e.text e.domain s n ret v a ∧
      match value with
      | none => True
      | some xs => ∃ p, BaseSpan e t a offset p xs := by
  have := active.stack.top
  have := abi.sp
  have src := handler.source ready.cells ready.state (ready.frames.ordinal ready.idle)
    abi target (by omega) input hit
  dsimp only
  cases value : SourceOp.value st.registers st.banks k.ids.head? sel with
  | none =>
    rw [value] at src
    obtain ⟨_, _, kept, missing, back⟩ := src
    exact ⟨m, _, _, fun _ _ => rfl, ready, caller,
      ⟨active.keep kept (fun _ _ _ => rfl), (kept 8 rfl).trans active.machine,
        (kept 9 rfl).trans active.dest⟩,
      ⟨(kept 18 rfl).trans fields.raw, (kept 19 rfl).trans fields.high, (kept 20 rfl).trans fields.low⟩,
      missing, back, trivial⟩
  | some xs =>
    rw [value] at src
    obtain ⟨p, _, ⟨_, _, kept, one, back⟩, borrow, _, stack, reader, small⟩ := src
    let a := SourceOp.output u p xs.length m
    have same (j : Nat) (away : j < BaseOp.base t+offset ∨ BaseOp.base t+offset+16 ≤ j) :
        a j = m j := SourceOp.output.keep (by omega)
    have state := ready.scratch (z := a) handler.ctrl.entry handler.space handler.arena
      handler.origin (fun j area => same j (by omega))
    have saved := caller.keep (a := a) (fun j area => same j (by omega))
    have := borrow.room
    obtain ⟨pointer, size⟩ := SourceOp.output.fields (m := m) (v := u)
      (show p < 2^64 by omega) (show xs.length < 2^64 by omega)
    rw [out] at pointer size
    have span : BaseSpan e t a offset p xs := ⟨pointer, size, borrow, stack, reader, small⟩
    exact ⟨a, _, _, same, state, saved,
      ⟨active.keep kept (fun j lo _ => same j (by omega)), (kept 8 rfl).trans active.machine,
        (kept 9 rfl).trans active.dest⟩,
      ⟨(kept 18 rfl).trans fields.raw, (kept 19 rfl).trans fields.high, (kept 20 rfl).trans fields.low⟩,
      one, back, ⟨p, span⟩⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
