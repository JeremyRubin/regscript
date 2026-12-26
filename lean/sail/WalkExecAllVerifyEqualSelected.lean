import WalkExecAllVerifyEqualFinish
import ExecVerifyEqualRead

/-! The second selector can alias the first. Only the right descriptor
  changes during the call, so the original bytes and length survive. -/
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

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

theorem BaseHandler.equalSelected
    (code : BaseOp.EqualRead (loadLinked e.text 0) sites.base sites.byte take sites.source)
    (compare : BaseOp.EqualCompare (loadLinked e.text 0) sites.base)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (args++rest)
      st s a z work calls cursor w)
    (ready : WriteState e lengths storage k (pos+1+args.length) rest (dispatchState st) m
      (Batch.unitCost work) (calls+1) cursor)
    (read : ReadStep e.v m a)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (abi : BaseArgs e.v t e.start b)
    (mapped : Mapped e.domain 1648 (BaseOp.base t))
    (active : BaseOp.EqualActive e.domain t u (e.start+248) m)
    (first : readLE m 8 (BaseOp.base t+536) = ptr)
    (left : readLE m 8 (BaseOp.base t+544) = xs.length)
    (x : SourceOp.Borrow e.domain m ptr xs)
    (cx : SourceOp.MeterClear (t 10) ptr xs.length)
    (apart : ptr+xs.length ≤ BaseOp.base t ∨ t 2 ≤ ptr) (small : xs.length ≤ 520)
    (target : u 10 = t 10) (out : u 12 = BaseOp.base t+16)
    (input : SourceOp.Args u (sites.base+285) sel)
    (hit : Link.AtPC e.text e.domain s fuel sites.source u m) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      ((SourceOp.value (dispatchState st).registers (dispatchState st).banks k.ids.head? sel).bind
        fun ys =>
          let cost := VM.units (max xs.length ys.length)
          if (dispatchState st).remaining < cost ∨ xs ≠ ys then none
          else some {dispatchState st with remaining := (dispatchState st).remaining-cost})
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+args.length) rest) := by
  have := active.stack.top
  have := abi.sp
  have := abi.reader
  have src := handler.source ready.cells ready.state (ready.frames.ordinal ready.idle)
    abi target (by omega) input hit
  have entry := handler.ctrl.entry
  have layout := handler.links.entry.toLayout
  have image := handler.move.image
  cases value : SourceOp.value (dispatchState st).registers (dispatchState st).banks
      k.ids.head? sel with
  | none =>
    rw [value] at src
    obtain ⟨_, _, saved, zero, reached⟩ := src
    have held := active.retain saved (a := m) (by omega) (fun _ _ _ _ => rfl)
    exact ready.failBase handler.control handler.links caller
      (code.second (ok := false) layout image reached held zero)
  | some ys =>
    rw [value] at src
    obtain ⟨p, _, ⟨n, r, saved, one, reached⟩, y, cy, _, _, limit⟩ := src
    let mem := SourceOp.output u p ys.length m
    have same (i : Nat) (away : i < BaseOp.base t+16 ∨ BaseOp.base t+32 ≤ i) :
        mem i = m i := SourceOp.output.keep (by omega)
    have held := active.retain saved (a := mem) (by omega) (fun i away _ _ => same i away)
    have next := code.second (ok := true) layout image reached held one
    have current := ready.scratch (z := mem) entry handler.space handler.arena handler.origin
      (fun i area => same i (by omega))
    have step : ReadStep e.v mem a :=
      fun i area pos fee => (same i (by omega)).trans (read i area pos fee)
    have := y.room
    have fields : readLE mem 8 (BaseOp.base t+16) = p ∧
        readLE mem 8 (BaseOp.base t+24) = ys.length := by
      rw [← out, show BaseOp.base t+24 = u 12+8 by omega]
      exact SourceOp.output.fields (by omega) (by omega)
    rw [target] at cy
    exact handler.compareEqual compare paid current step (caller.keep (fun i live =>
      same i (by omega))) abi mapped (fuel := n+1) next held
      ((read_same _ _ fun i lo _ => same i (by omega)).trans first)
      ((read_same _ _ fun i lo _ => same i (by omega)).trans left)
      fields.1 fields.2 (x.keep (fun i lo hi => same i (by omega))) y cx cy (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
