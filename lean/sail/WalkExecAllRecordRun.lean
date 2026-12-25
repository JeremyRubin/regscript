import WalkExecAllRecords
import WalkExecAllAdmission

/-! Compose argument loading, a service-using callee, and the next record. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

variable {svc : Link.Services} {m : Model} {s : Cpu} {st : State}
  {effects : ReleaseControl.Effects State} {call : ReleaseControl.Invoke State}
  {dir : ReleaseControl.Directory} {ids : List Nat} {ifs pos : Nat}
  {b id : UInt8} {args : List Arg} {bs next rest : Bytes}
  {atom : ReleaseControl.Atom} {more : List Call}
  {back post : State → Cpu → Prop}

/-- Keep the result equation available when proving the callee invariant.
    A failed load skips the entire routine, including admission checks. -/
theorem Run.joinLoad {α β : Type} {out : Option α} {next : α → Option β}
    {back : α → Cpu → Prop} {post : β → Cpu → Prop}
    (run : Run m s out back)
    (cont : ∀ {loaded t}, out = some loaded → back loaded t →
      ServiceRun svc m t (next loaded) post) :
    ServiceRun svc m s (out.bind next) post := by
  apply Link.ThroughServices.bind (run.services (svc := svc))
  intro t result
  cases out with
  | none => exact Link.ThroughServices.done result
  | some u => exact cont rfl result

theorem ServiceRun.map {α : Type} {out : Option α} {p q : α → Cpu → Prop}
    (run : ServiceRun svc m s out p) (keep : ∀ {x t}, p x t → q x t) :
    ServiceRun svc m s out q := by
  apply Link.ThroughServices.map run
  intro t h
  cases out with
  | none => exact h
  | some x => exact keep (x := x) h

/-- BATCH charges dispatch before loading each record, including the first. -/
theorem invokeRecord.batch (meter : UnitDispatch effects) :
    invokeRecord (callEffects effects call ids ifs) dir.cursorBanks 0x5d id args st =
      ReleaseBatch.invoke (callEffects effects call ids ifs) dir.cursorBanks
        ⟨id.toNat,args⟩ st := by
  have paid := meter st
  simp only [invokeRecord, recordArgs, recordState, true_and, ↓reduceIte, callEffects,
    ReleaseBatch.invoke, bind]
  cases debit : effects.debit 1 st with
  | none =>
    rw [debit, Option.map_none] at paid
    split at paid
    · rename_i empty
      rw [if_pos empty]
      rfl
    contradiction
  | some charged =>
    rw [debit, Option.map_some] at paid
    split at paid
    · contradiction
    rename_i room
    rw [if_neg room, Option.bind_some, Option.some.inj paid]

/-- The saved caller state precedes loading the arguments. Only RESTORE
    applies a write mask, and only BATCH continues reading records. -/
theorem AfterRecord.run (after : AfterRecord dir id args next b atom rest)
    (meter : UnitDispatch effects)
    (first : ServiceRun svc m s
      (invokeRecord (callEffects effects call ids ifs) dir.cursorBanks b id args st) back)
    (direct : b = 0x5c → ∀ {u t}, back u t → ServiceRun svc m t (some u) post)
    (restore : b = 0x5e → ∀ {mask}, dir.returns[id.toNat]? = some mask →
      ∀ {u t}, back u t → ServiceRun svc m t (some (effects.restore mask st u)) post)
    (batch : b = 0x5d → ∀ {calls}, Records dir next calls rest → ∀ {u t}, back u t →
      ServiceRun svc m t (visit (callEffects effects call ids ifs) dir.cursorBanks calls u) post) :
    ServiceRun svc m s (runAtom effects call ids ifs pos st atom) post := by
  cases after with
  | direct =>
    simp only [invokeRecord, recordArgs, recordState, show (0x5c : UInt8) ≠ 0x5d by decide,
      false_and, ↓reduceIte, callEffects] at first
    simp only [runAtom, runDirect, bind, callEffects, ← Option.bind_assoc]
    exact first.bind (fun h => direct rfl h)
  | restore returned =>
    simp only [invokeRecord, recordArgs, recordState, show (0x5e : UInt8) ≠ 0x5d by decide,
      false_and, ↓reduceIte, callEffects] at first
    simp only [runAtom, runDirect, bind, callEffects, ← Option.bind_assoc]
    exact first.bind (fun h => restore rfl returned h)
  | batch later =>
    rw [invokeRecord.batch meter] at first
    simp only [runAtom, ReleaseBatch.execute, visit, bind]
    exact first.bind (fun h => batch rfl later h)

/-- Resume at the first unread byte after each completed call. The
    terminator is consumed exactly once, including for nullary calls. -/
theorem Records.run {ready : Bytes → State → Cpu → Prop}
    (records : Records dir bs more rest) (meter : UnitDispatch effects)
    (step : ∀ {id arity : UInt8} {tail args next u t}, id ≠ 255 →
      (arities dir)[id.toNat]? = some arity →
      readArgs dir.cursorBanks.length arity.toNat tail = some (args,next) →
      ready (id::tail) u t → ServiceRun svc m t
        (invokeRecord (callEffects effects call ids ifs) dir.cursorBanks 0x5d id args u) (ready next))
    (stop : ∀ {u t}, ready (255::rest) u t → ServiceRun svc m t (some u) post)
    (entry : ready bs st s) :
    ServiceRun svc m s (visit (callEffects effects call ids ifs) dir.cursorBanks more st) post := by
  induction records generalizing st s with
  | stop => exact stop entry
  | call valid lookup parsed _ ih =>
    have first := step valid lookup parsed entry
    rw [invokeRecord.batch meter] at first
    rw [visit]
    exact first.bind (fun h => ih stop h)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
