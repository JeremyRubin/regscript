import WalkExecAllReductionVector
import WalkExecAllBaseFetch
import WalkExecAllJoinBitsFields

/-! Execute the packed SUM_ABS handler. The cleared descriptor is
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
  obtain ⟨l, r, flags, rfl, valid⟩ := reductionFields initial.fields family
  obtain ⟨_, _, invoke, hit⟩ := ready
  have entry := handler.ctrl.entry
  obtain ⟨mapped, above, room, apart⟩ := initial.readerSpace entry handler.space
  have := initial.active.stack.top
  have first := handler.operand (prior := []) (sel := l) (tail := r::flags::rest)
    (ret := sites.base+44) (offset := 536) paid before initial rfl
    (fun _ area _ => reductionRAM.keep (by omega)) (initial.reductionInput entry handler.space)
    invoke.toByteCaller invoke.link invoke.state invoke.input invoke.buffer (by decide) hit
  obtain ⟨a1, _, _, writes, input, live, ok, back, data⟩ := first
  have keep (j : Nat) (area : j < BaseOp.base t ∨ t 2 ≤ j)
      (rd : j < t 11+16 ∨ t 11+24 ≤ j) : a1 j = m j :=
    (writes j (by omega) rd).trans (reductionRAM.keep (by omega))
  rw [model.run _ _ _ _ _ _ (dispatchState st) family paid.data.2.clean, reductionResult]
  cases value : SourceOp.value (dispatchState st).registers (dispatchState st).banks
      k.ids.head? l with
  | none =>
    rw [value] at ok
    exact handler.rejectBase paid before initial keep
      (code.reads.missing handler.links.entry.toLayout handler.move.image back live ok)
  | some xs =>
    rw [value] at data ok
    obtain ⟨p, high⟩ := data
    obtain ⟨mem, _, _, changed, tail, held, selector, flag, next⟩ := code.reads.run
      handler.links.leaf back live ok mapped above initial.header initial.wire apart input
    obtain ⟨_, spills, current⟩ := initial.readState entry handler.space handler.arena
      handler.origin before paid
      (fun j area rd => (changed j (by omega) rd).trans (keep j area rd)) tail
    have saved := initial.caller.keep spills
    have left := high.keep (a := mem) (fun j lo hi => changed j (by omega) (by omega))
      (fun j area rd => changed j (by omega) rd)
    rw [Option.bind_some]
    by_cases scalar : flags.toNat < 128
    · rw [if_pos scalar] at next
      rw [if_pos scalar, Option.bind_some]
      have zero : readLE mem 8 (BaseOp.base t+16) = 0 := by
        refine (read_same _ _ ?_).trans (reductionRAM.zero (t := t) (m := m))
        intro j lo hi
        exact (changed j (by omega) (by omega)).trans (writes j (by omega) (by omega))
      exact handler.computeReduction code write current saved initial.abi mapped next.2 held
        next.1 valid selector left zero (by rw [if_pos scalar])
    rw [if_neg scalar] at next ⊢
    exact handler.reductionVector code write current saved initial.abi mapped room next held
      selector flag scalar valid left

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
