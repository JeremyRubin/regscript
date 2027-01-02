import WalkExecAllSighashFlag
import WalkExecAllSighashFetch

/-! Combine the reader, fee, flag, position, cache and writer proofs
  without requiring a callback on a hit or on malformed input. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge BaseOp

variable {e : Main} {v w t u : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor i fuel pc start : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {parts : List Bytes}
  {sel : UInt8} {tags rest : Bytes}
  {b : UInt8} {slot len : Nat}

open CSource.Sighash BaseOp.Sighash

variable {svc : Link.Services} {effects : ReleaseControl.Effects State}
  {defs : List Routine} {flag : UInt8} {row : Fin 7} {d : Digest}

theorem BaseHandler.sighash
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (resolve : FlagCode (loadLinked e.text 0) sites.base sites.source)
    (code : CacheCode (loadLinked e.text 0) sites.base)
    (store : DigitsWrite (loadLinked e.text 0) sites.base writer)
    (write : StepWriter e lengths storage writer)
    (installed : InstalledServices e svc)
    (model : SighashEffects svc.context (e.activation.origin e.dir) effects) :
    ∀ {k pos b operand rest}, UInt8.toNat b / 16 = 13 → UInt8.toNat operand ≤ 47 →
      ServiceOrdinaryStep svc e (Cells e lengths storage) effects defs k pos b [operand] rest := by
  intro k pos b operand rest family low st s a z work calls cursor w paid
  obtain ⟨m,t,q,before,initial⟩ := paid.sighashEntry (sites := sites) handler.links
    handler.ctrl.entry family low
  have resolved := handler.sighashFlag resolve paid before initial family low
  rw [model.run k.ids pos b operand (dispatchState st) family low paid.data.2.clean, sighashResult]
  split at resolved
  case isFalse =>
    rename_i short
    rw [if_neg short]
    exact Link.ThroughServices.done resolved
  rename_i enough
  rw [if_pos enough]
  cases kind : VM.hashType {registers := (dispatchState st).registers} (expanded operand) with
  | none =>
    rw [kind] at resolved
    exact Link.ThroughServices.done resolved
  | some flag =>
    rw [kind] at resolved
    dsimp only at resolved
    by_cases ok : (VM.CCrypto.sighashSlot flag).toNat < 7
    · rw [if_pos ok] at resolved
      obtain ⟨_,_,_,current,caller,frame,byte,index,hit⟩ := resolved
      obtain ⟨after, saved, cache, _, _, live, actual, position, branch⟩ :=
        handler.sighashPosition (operand := expanded operand) (flag := flag) code initial.abi
          current caller ok frame byte index hit
      have fetched := handler.sighashFetch (flag := flag) (effects := effects) (defs := defs)
        code store write initial.abi after saved installed cache ok live actual position branch
      unfold sighashOutput at fetched
      simp only [Option.bind_some]
      exact fetched
    rw [if_neg ok] at resolved
    simp only [Option.bind_some, cached, dif_neg ok, Option.bind_none]
    exact Link.ThroughServices.done resolved

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
