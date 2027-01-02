import WalkExecAllDigits
import WalkExecAllDigitsMemory

/-! Decode compact and full DIGITS entries at their physical cursor. -/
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

theorem BaseHandler.digits
    (code : BaseOp.DigitsCode (loadLinked e.text 0) sites.base sites.byte sites.source writer)
    (write : StepWriter e lengths storage writer) (model : DigitsEffects effects) :
    BaseBody e (Cells e lengths storage) effects defs sites 9 := by
  intro k pos b args rest st s a z work calls cursor w t q m family _ paid before initial ready
  obtain ⟨x, tail, u, fuel, rfl, size, active, _, _, high, hit⟩ := ready
  obtain ⟨lo, extra, hi, off, ok, rfl, form⟩ := digitsShape (x := x) size
  obtain ⟨_, read, spills, current, result⟩ :=
    initial.digitsMemory (sites := sites) handler.ctrl.entry handler.space handler.arena handler.origin
      before paid code.read handler.links form active high hit
  rw [model.run _ _ _ _ _ _ _ _ _ (dispatchState st) family form paid.data.2.clean]
  split at result
  · rename_i valid
    rw [if_pos valid]
    obtain ⟨_, _, mapped, live, target, out, args, first, low, offset, next⟩ := result
    exact handler.digitsSource code write paid current read (initial.caller.keep spills)
      initial.abi mapped live target out args first low offset next
  rename_i invalid
  rw [if_neg invalid]
  exact current.failBase handler.control handler.links (initial.caller.keep spills) result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
