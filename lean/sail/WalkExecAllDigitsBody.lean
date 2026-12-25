import WalkExecAllDigits
import WalkExecAllDigitsMemory

/-! The scanned DIGITS instruction supplies exactly three bytes.
  Recover the field split once and continue after the first byte. -/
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
  obtain ⟨hi, tail, u, fuel, rfl, size, active, _, _, high, hit⟩ := ready
  obtain ⟨lo, off, rfl⟩ : ∃ lo off, tail = [lo, off] := by
    change tail.length = 2 at size
    match tail with
    | [x,y] => exact ⟨x, y, rfl⟩
    | [] | [_] | _::_::_::_ => simp only [List.length_cons, List.length_nil] at size; omega
  have len : pos+1+([hi,lo,off]++rest).length = pos+4+rest.length := by
    change pos+1+(hi::lo::off::rest).length = pos+4+rest.length
    simp only [List.length_cons]
    omega
  rw [len] at active high hit
  have entry := handler.ctrl.entry
  obtain ⟨mapped, above, room, header, wire, apart, input⟩ :=
    initial.digitsReader entry handler.space
  obtain ⟨_, _, live, target, out, args, first, low, offset, tail, next⟩ :=
    code.read.run (hi := hi) handler.links.leaf hit active mapped above room header wire
      apart input high
  obtain ⟨read, spills, current⟩ := initial.digitsMemory entry handler.space handler.arena
    handler.origin before paid tail
  rw [model.run _ _ _ _ _ _ (dispatchState st) family paid.data.2.clean]
  exact handler.digitsSource code write paid current read (initial.caller.keep spills)
    initial.abi mapped live target out args first low offset next

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
