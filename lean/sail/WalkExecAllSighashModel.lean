import ExecSighashDebit
import WalkExecAllConstantModel
import RegScript.Base
import RegScript.CSource.Site.Cache

/-! SIGHASH pays before it resolves a register flag. Site selection
  precedes lookup, so a cached flag only applies at the selected site. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open CSource.Sighash

def sighashProvider (ctx : VM.Context) : HostDigest := fun site flag => do
  let bytes ← ctx.sighash site.toNat flag
  if fits : bytes.length = 32 then some ⟨bytes, fits⟩ else none

theorem sighashProvider.reply (ctx : VM.Context) (site : UInt32) (flag : UInt8) :
    let reply := (ctx.sighash site.toNat flag).getD []
    (sighashProvider ctx site flag).isSome = decide (reply.length = 32) ∧
      ∀ d, sighashProvider ctx site flag = some d → d.val = reply := by
  unfold sighashProvider
  cases ctx.sighash site.toNat flag with
  | none => exact ⟨rfl, fun _ h => by contradiction⟩
  | some xs =>
    by_cases ok : xs.length = 32
    · simp [ok]
    simp [ok]

def sighashResult (ctx : VM.Context) (offset : Nat) (b operand : UInt8) (st : State) :=
  if 25 ≤ st.remaining then
    (VM.hashType {registers := st.registers} operand).bind fun flag =>
      let site := (VM.codePosition offset operand).toUInt32
      (cached (sighashProvider ctx) (st.cache.atSite site) flag).bind fun (d, cache) =>
        writeValue {st with remaining := st.remaining-25, cache} b d.val
  else none

structure SighashEffects (ctx : VM.Context) (start : Nat)
    (effects : ReleaseControl.Effects State) : Prop where
  run : ∀ (ords : List Nat) (pos : Nat) (b operand : UInt8) (st : State),
    b.toNat/16 = 13 → operand.toNat ≤ 47 → st.code = [] →
    effects.ordinary ords pos b [operand] st = sighashResult ctx (start+pos) b (BaseOp.Sighash.expanded operand) st

theorem SighashEffects.store (ctx : VM.Context) (offset : Nat) (b operand : UInt8)
    (st : State) (clean : st.code = []) :
    (do
      let (_, u) ← (do
        let arg ← ReleaseMachine.codeByte
        ReleaseMachine.debit 25
        let flag ← liftM (VM.hashType {registers := (← (MonadState.get : ReleaseMachine.Op State)).registers} arg)
        let pos := (VM.codePosition offset arg).toUInt32
        ReleaseMachine.changeCache (fun c => c.atSite pos)
        let prior ← ReleaseMachine.getCache
        let (digest, cache) ← liftM (cached (sighashProvider ctx) prior flag)
        ReleaseMachine.changeCache fun _ => cache
        ReleaseMachine.write (b.toNat % 16) digest.val : ReleaseMachine.Op Unit)
          {st with code := [operand]}
      guard u.code.isEmpty
      return u) = sighashResult ctx offset b operand st := by
  by_cases enough : 25 ≤ st.remaining
  case neg =>
    simp [sighashResult, enough, bind, StateT.bind, ReleaseMachine.codeByte, ReleaseMachine.debit]
  rw [sighashResult, if_pos enough]
  have lifted {α : Type} (v : Option α) (s : State) :
      (liftM v : ReleaseMachine.Op α) s = v.map (fun x => (x,s)) := by
    cases v <;> rfl
  have read (s : State) : (MonadState.get : ReleaseMachine.Op State) s = some (s,s) := rfl
  have select (s : State) (f : Cache → Cache) :
      ReleaseMachine.changeCache f s = some ((),{s with cache := f s.cache}) := rfl
  have cache (s : State) : ReleaseMachine.getCache s = some (s.cache,s) := rfl
  simp only [bind, StateT.bind, ReleaseMachine.codeByte, pure, Option.bind_some,
    ReleaseMachine.debit, if_pos enough, read, lifted, select, cache]
  cases VM.hashType {registers := st.registers} operand with
  | none => rfl
  | some flag =>
    simp only [Option.map_some, Option.bind_some]
    cases cached (sighashProvider ctx)
        (st.cache.atSite (VM.codePosition offset operand).toUInt32) flag with
    | none => rfl
    | some pair =>
      obtain ⟨d, cache⟩ := pair
      have eq := writeValue.store {st with remaining := st.remaining-25, cache}
        b d.val (by rw [d.property]; decide)
      rw [clean] at eq ⊢
      exact eq

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
