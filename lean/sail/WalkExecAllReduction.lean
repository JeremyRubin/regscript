import WalkExecAllReductionVector
import WalkExecAllReductionRead

/-! Execute the REDUCE handler. The cleared descriptor is
  retained on the pivot path, while a vector performs a second lookup. -/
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

theorem BaseHandler.reduction
    (code : ReductionCode e sites writer)
    (write : StepWriter e lengths storage writer) (model : ReductionEffects effects) :
    BaseBody e (Cells e lengths storage) effects defs sites 10 := by
  intro k pos b args rest st s a z work calls cursor w t q m family _ paid before initial ready
  obtain ⟨x,y,extra,l,r,flags,ok,rfl,form,valid⟩ := reductionFields initial.fields family
  obtain ⟨_, _, invoke, hit⟩ := ready
  have entry := handler.ctrl.entry
  have layout := handler.links.entry.toLayout
  have image := handler.move.image
  obtain ⟨mapped, _, room, _⟩ := initial.readerSpace entry handler.space
  obtain ⟨mem, spills, current, result⟩ := initial.readReduction (sites := sites)
    entry handler.space handler.arena handler.origin before paid code.reads handler.links form invoke hit
  have caller := initial.caller.keep spills
  rw [model.run _ _ _ _ _ _ _ _ _ _ (dispatchState st) family form paid.data.2.clean]
  by_cases good : ok = true
  case neg =>
    rw [if_neg good] at result ⊢
    exact current.failBase handler.control handler.links caller result
  rw [if_pos good] at result ⊢
  obtain ⟨v, _, args, target, out, input, selector, flag, zero, reached⟩ := result
  have := args.stack.top
  have := initial.abi.sp
  have src := handler.source current.cells current.state (current.frames.ordinal current.idle)
    initial.abi target (by omega) input reached
  unfold reductionResult
  cases value : SourceOp.value (dispatchState st).registers (dispatchState st).banks
      k.ids.head? l with
  | none =>
    rw [value] at src
    obtain ⟨_, _, kept, missing, back⟩ := src
    have live : BaseOp.ByteCaller e.domain t _ (e.start+273) mem :=
      ⟨args.keep kept (fun _ _ _ => rfl), (kept 8 rfl).trans args.machine,
        (kept 9 rfl).trans args.dest, (kept 18 rfl).trans args.reader⟩
    exact current.failBase handler.control handler.links caller
      (code.reads.missing layout image back live missing)
  | some xs =>
    rw [value] at src
    obtain ⟨p, _, ⟨_, _, kept, one, back⟩, borrow, _, stack, reader, small⟩ := src
    let a1 := SourceOp.output v p xs.length mem
    have same (j : Nat) (away : j < BaseOp.base t+8 ∨ BaseOp.base t+24 ≤ j) :
        a1 j = mem j := SourceOp.output.keep (by omega)
    have live : BaseOp.ByteCaller e.domain t _ (e.start+273) a1 :=
      ⟨args.keep kept (fun j lo _ => same j (by omega)), (kept 8 rfl).trans args.machine,
        (kept 9 rfl).trans args.dest, (kept 18 rfl).trans args.reader⟩
    have state := current.scratch (z := a1) entry handler.space handler.arena handler.origin
      (fun j area => same j (by omega))
    have saved := caller.keep (a := a1) (fun j area => same j (by omega))
    have := borrow.room
    obtain ⟨pointer, size⟩ := SourceOp.output.fields (m := mem) (v := v)
      (show p < 2^64 by omega) (show xs.length < 2^64 by omega)
    rw [out] at pointer size
    have left : BaseSpan e t a1 8 p xs := ⟨pointer, size, borrow, stack, reader, small⟩
    have bits := (read_same _ _ (fun j lo hi => same j (by omega))).trans flag
    have pivot := (read_same _ _ (fun j lo hi => same j (by omega))).trans selector
    obtain ⟨_, _, held, next⟩ := code.reads.run image back live one mapped bits
    rw [Option.bind_some]
    by_cases scalar : flags.toNat < 128
    · rw [if_pos scalar] at next
      rw [if_pos scalar, Option.bind_some]
      have cleared := (read_same _ _ (fun j lo hi => same j (by omega))).trans zero
      exact handler.computeReduction code write state saved initial.abi mapped next.2 held
        next.1 valid pivot bits left cleared (by rw [if_pos scalar])
    rw [if_neg scalar] at next ⊢
    exact handler.reductionVector code write state saved initial.abi mapped room next held
      pivot bits scalar valid left

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
