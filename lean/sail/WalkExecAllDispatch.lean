import WalkExecAllMain
import WalkExecStoreResult

/-! Every scanned frame uses the same dispatch debit. Handlers start
  from the linked instruction hit and the memory that actually holds
  the new receipt. No handler runs when the debit fails. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

open Verifier CSource.Charge Native.Execute

variable {e : Main} {k : Scope} {pos cursor loops : Nat} {wire tail : Bytes} {b : UInt8}
  {s : Cpu} {a z : RAM} {work : Work} {calls : UInt32} {st : State} {inv : DataInvariant}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem Boundary.reject (h : Boundary e k pos wire st s a work calls cursor)
    (failure : FailedRange e.text e.domain s e.v e.caller e.pc a e.site e.owner) :
    e.result none s := by
  obtain ⟨z, same, done⟩ := failure
  exact ⟨z, done, h.kept.store same.store, by simp⟩

/-- A handler sees the pre-debit invariant as well as the exact bytes
    and control frames preserved by the header read and debit. -/
structure Paid (e : Main) (inv : DataInvariant) (k : Scope) (pos : Nat)
    (b : UInt8) (tail : Bytes) (st : State) (s : Cpu) (a z : RAM)
    (work : Work) (calls : UInt32) (cursor : Nat) (w : Registers) : Prop where
  before : Boundary e k pos (b::tail) st s a work calls cursor
  data : inv k pos (b::tail) st a
  funded : work.remaining.toNat ≠ 0
  op : Instruction e.text e.domain s e.v w e.caller e.pc z e.site e.start e.owner e.program
    e.dir.routines.length e.addr e.bytes (Batch.unitCost work) (calls+1)
    ((k.reader e.activation e.dir pos (b::tail)).afterId e.program) e.activation.stack b tail
  writes : BeforeArgs e.v z a
  frames : LiveFrames e.v z ((k.reader e.activation e.dir pos (b::tail)).afterId e.program) (k.saved e.activation) k.ids

def PaidStep {α : Type} (e : Main) (inv : DataInvariant) (effects : ReleaseControl.Effects State)
    (defs : List Routine) (k : Scope) (pos : Nat) (b : UInt8) (tail : Bytes)
    (action : State → Option α) (post : α → Cpu → Prop) :=
  ∀ {st s a z work calls cursor w}, Paid e inv k pos b tail st s a z work calls cursor w →
    Run (e.model inv effects defs) s (action (dispatchState st)) post

def ServicePaidStep {α : Type} (svc : Link.Services)
    (e : Main) (inv : DataInvariant) (effects : ReleaseControl.Effects State)
    (defs : List Routine) (k : Scope) (pos : Nat) (b : UInt8) (tail : Bytes)
    (action : State → Option α) (post : α → Cpu → Prop) :=
  ∀ {st s a z work calls cursor w}, Paid e inv k pos b tail st s a z work calls cursor w →
    ServiceRun svc (e.model inv effects defs) s (action (dispatchState st)) post

variable {svc : Link.Services}

theorem PaidStep.services {α : Type} {action : State → Option α} {post : α → Cpu → Prop}
    (step : PaidStep e inv effects defs k pos b tail action post) :
    ServicePaidStep svc e inv effects defs k pos b tail action post :=
  fun paid => (step paid).services

theorem ServicePaidStep.dispatch {α : Type} {f : ReleaseControl.Frame}
    {action : State → Option α} {post : α → Cpu → Prop}
    (step : ServicePaidStep svc e inv effects defs k pos b tail action post)
    (headers : Headers e.text e.bytes e.addr e.start)
    (finish : ExecFinish e.text e.site e.start) (entry : DequeCaller e.domain e.v e.caller e.pc)
    (meter : UnitDispatch effects)
    (read : Extensions.reader e.dir none loops b tail = some f) (normal : f ≠ .ordinary .success)
    (live : e.live inv k pos (b::tail) st s) :
    ServiceRun svc (e.model inv effects defs) s ((effects.debit 1 st).bind fun u => action (effects.dispatch u)) post := by
  obtain ⟨a, work, calls, cursor, h, data⟩ := live
  have active := h.walk.inside (by rw [h.head]; simp)
  rw [show ((effects.debit 1 st).bind fun u => action (effects.dispatch u)) =
        ((effects.debit 1 st).map effects.dispatch).bind action by
          cases effects.debit 1 st <;> rfl, meter, ← h.balance]
  split
  · rename_i empty
    have more : (k.reader e.activation e.dir pos (b::tail)).pos < (k.reader e.activation e.dir pos (b::tail)).len := by
      simp [Scope.reader]
    have failed := active.1.depleted finish headers.cost entry more empty
    exact Link.ThroughServices.done (h.reject failed)
  rename_i funded
  obtain ⟨w, z, op, writes, frames⟩ := active.1.paid headers entry h.walk.2 h.head
    (frameFacts read normal).1 funded
  exact step ⟨h, data, funded, op, writes, frames⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
