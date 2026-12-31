import WalkExecAllReductionCompute

/-! A vector selector resolves against the original cells. Its span
  may alias the left span. Only the descriptor itself is new. -/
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

variable {l r flags : UInt8} {total p i : Nat} {ys : Bytes}

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

theorem BaseHandler.reductionVector
    (code : ReductionCode e sites writer)
    (write : StepWriter e lengths storage writer)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (abi : BaseArgs e.v t e.start b)
    (mapped : Mapped e.domain 1648 (BaseOp.base t))
    (room : t 10+352 ≤ 2^64)
    (hit : Link.AtPC e.text e.domain s fuel (sites.base+453) u m)
    (active : BaseOp.ByteCaller e.domain t u (e.start+258) m)
    (selector : readLE m 1 (BaseOp.base t+1583) = r.toNat)
    (flag : readLE m 1 (BaseOp.base t+1559) = flags.toNat)
    (vector : ¬flags.toNat < 128) (valid : flags.toNat / 8 % 16 < 6)
    (left : BaseSpan e t m 8 p xs) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      ((SourceOp.value st.registers st.banks k.ids.head? r).bind fun ys =>
        (reductionOutput r flags xs ys).bind (writeValue st b))
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  have image := handler.move.image
  have layout := handler.links.entry.toLayout
  have entry := handler.ctrl.entry
  have := active.stack.top
  have := abi.sp
  have := abi.reader
  obtain ⟨v, _, args, target, out, input, reached⟩ :=
    code.reads.vector image hit active mapped room selector
  have src := handler.source ready.cells ready.state (ready.frames.ordinal ready.idle)
    abi target (by omega) input reached
  cases value : SourceOp.value st.registers st.banks k.ids.head? r with
  | none =>
    rw [value] at src
    obtain ⟨_, _, kept, zero, back⟩ := src
    have held : BaseOp.ByteCaller e.domain t _ (e.start+258) m :=
      ⟨args.keep kept (fun _ _ _ => rfl), (kept 8 rfl).trans args.machine,
        (kept 9 rfl).trans args.dest, (kept 18 rfl).trans args.reader⟩
    exact ready.failBase handler.control handler.links caller
      (code.reads.absent layout image back held zero)
  | some ys =>
    rw [value] at src
    obtain ⟨i, nz, ⟨_, _, kept, one, back⟩, borrow, _, _, _, _⟩ := src
    let mem := SourceOp.output v i ys.length m
    have same (j : Nat) (away : j < BaseOp.base t+1560 ∨ BaseOp.base t+1576 ≤ j) :
        mem j = m j := SourceOp.output.keep (by omega)
    have held : BaseOp.ByteCaller e.domain t _ (e.start+258) mem :=
      ⟨args.keep kept (fun j lo hi => same j (by omega)), (kept 8 rfl).trans args.machine,
        (kept 9 rfl).trans args.dest, (kept 18 rfl).trans args.reader⟩
    have current := ready.scratch (z := mem) entry handler.space handler.arena handler.origin
      (fun j area => same j (by omega))
    have saved := caller.keep (a := mem) (fun j live => same j (by omega))
    have high := left.keep (a := mem) (fun j lo hi => same j (by omega))
      (fun j area _ => same j (by omega))
    have := borrow.room
    have fields : readLE mem 8 (BaseOp.base t+1560) = i ∧
        readLE mem 8 (BaseOp.base t+1568) = ys.length := by
      rw [← out, show BaseOp.base t+1568 = v 12+8 by omega]
      exact SourceOp.output.fields (by omega) (by omega)
    have next := code.reads.resume handler.links.code layout image back held one mapped
      high.size fields.2 ((read_same _ _ fun j lo hi => same j (by omega)).trans flag)
    rw [Option.bind_some]
    by_cases bad : ys.length ≠ xs.length
    · rw [if_pos bad] at next
      rw [reductionOutput.mismatch vector bad]
      exact current.failBase handler.control handler.links saved next
    rw [if_neg bad] at next
    obtain ⟨_, _, live, bits, go⟩ := next
    exact handler.computeReduction code write current saved abi mapped go live bits valid
      ((read_same _ _ fun j lo hi => same j (by omega)).trans selector)
      ((read_same _ _ fun j lo hi => same j (by omega)).trans flag) high fields.1
      (by rw [if_neg vector]; exact ⟨nz, borrow, by omega⟩)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
