import RegScript.CSource.Public.Resident
import RegScript.BaseMode
import RegScript.Scheduled

namespace RegScript.CSource.Public
open PooledEntry

structure Presentation where
  machine : Machine
  items : List Bytes
  transmitted : Nat

abbrev Authenticate := Host.Output → List Bytes → Option ReleaseTransport.Input

def residentAuth (decoder : ReleaseHost.Decoder) : Authenticate := fun spent witness =>
  (ReleaseHost.authenticateWith decoder spent witness).map fun e => ⟨e,none⟩

/-- Take the machine context and decoded program from the authenticated
candidate. The transmitted length still belongs to the original item. -/
def present (order : BatchCursor.Order) (scratch layoutScratch : Driver.Scratch)
    (auth : Authenticate) (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) :
    Option Presentation := do
  let input ← tx.inputs[idx.toNat]?
  let resolved ← auth input.spent witness
  let stream :: item :: tail := witness | none
  let ctx := ReleaseHost.context tx idx input resolved.envelope
  let host : ReleaseMachine.Host := {
    context := ctx, schnorr := fun d pk sig msg => some (ctx.schnorr d pk sig msg)
    mainSize := 0, siteAt := fun _ _ => none }
  return ⟨⟨order,scratch,layoutScratch,host,resolved.schedule⟩,
    stream :: resolved.envelope.program :: tail,item.length⟩

def publishedResult (ticks : UInt32) : Option Presentation → Observation
  | none => ReleasePublic.zero
  | some p => ExecutionReads.pooled p.machine.schedule p.machine.host p.items p.transmitted ticks

theorem resident_result (order : BatchCursor.Order) (scratch layoutScratch : Driver.Scratch)
    (decoder : ReleaseHost.Decoder) (tx : Host.Tx) (idx : UInt32)
    (witness : List Bytes) (ticks : UInt32) :
    publishedResult ticks (present order scratch layoutScratch (residentAuth decoder) tx idx witness) =
      BaseMode.verifyUsing decoder Hash.sha256 tx idx witness ticks := by
  unfold present BaseMode.verifyUsing BaseMode.verifyComparing ReleaseHost.presentedUsing
  cases tx.inputs[idx.toNat]? with
  | none => rfl
  | some input =>
    simp only [residentAuth,ReleaseHost.authenticateWith,bind,Option.bind_some]
    cases ReleaseHost.authenticateUsing Hash.sha256 decoder input.spent witness with
    | none => rfl
    | some e =>
      rcases witness with _|⟨_,_|⟨_,_⟩⟩ <;> rfl

theorem scheduled_result (order : BatchCursor.Order) (scratch layoutScratch : Driver.Scratch)
    (decoder : ZstdTransport.Decoder) (tx : Host.Tx) (idx : UInt32)
    (witness : List Bytes) (ticks : UInt32) :
    publishedResult ticks (present order scratch layoutScratch
      (ReleaseTransport.authenticate decoder) tx idx witness) =
      Scheduled.present decoder ExecutionReads.pooled tx idx witness ticks := by
  unfold present Scheduled.present
  cases tx.inputs[idx.toNat]? with
  | none => rfl
  | some input =>
    simp only [bind,Option.bind_some]
    cases ReleaseTransport.authenticate decoder input.spent witness with
    | none => rfl
    | some resolved =>
      rcases witness with _|⟨_,_|⟨_,_⟩⟩ <;> rfl

def presentationFailure (w : DeclaredWorkspace.Workspace) (ticks : UInt32)
    (input : Option Presentation) : Option BatchCursor.Request := do
  let p ← input
  failedRequest p.machine w (fun _ _ _ => true) p.items p.transmitted (some ticks)

/-- Host calls request both stores. Either missing result would leave
the execution undefined, separate from a published rejection. -/
noncomputable def publish (a : Workspace.Allocator) (c : Workspace.Cleanup)
    (ticks : UInt32) (input : Option Presentation)
    (w : DeclaredWorkspace.Workspace) (bytes : Nat) (fields : Workspace.Store) :
    Option (Workspace.Result Observation) := do
  let some p := input | return ⟨ReleasePublic.zero,fields,[]⟩
  let result ← verifyWithMemory a c p.machine w bytes fields (fun _ _ _ => true) p.items
    (run .pooled RestrictedC.Verifier.Walk.importedPooled ⟨p.items.length,p.transmitted⟩
      (some ticks) (some {}))
  let balance ← result.value.balance
  let receipt ← result.value.output
  return ⟨⟨result.value.ok,balance,receipt⟩,result.fields,result.trace⟩

theorem publish_eq (a : Workspace.Allocator) (c : Workspace.Cleanup)
    (ticks : UInt32) (input : Option Presentation)
    (w : DeclaredWorkspace.Workspace) (bytes slots : Nat) (prior : Bool) :
    let failure := presentationFailure w ticks input
    publish a c ticks input w bytes (Workspace.finalFields prior slots) =
      some ⟨if failure.isSome then ReleasePublic.zero else publishedResult ticks input,
        Workspace.finalFields (if input.isSome then failure.isSome else prior) slots,[]⟩ := by
  cases input with
  | none => rfl
  | some p =>
    simp only [publish,execute_pooled,pooledFailure,presentationFailure,bind,Option.bind_some]
    by_cases failed : (failedRequest p.machine w (fun _ _ _ => true)
      p.items p.transmitted (some ticks)).isSome = true
    · simp only [failed,↓reduceIte]
      rfl
    · simp only [Bool.not_eq_true _ |>.mp failed]
      rfl

theorem publish_fresh (a : Workspace.Allocator) (fits : a.fits) (pre : UInt64)
    (s : Workspace.Storage) (c : Workspace.Cleanup) (ticks : UInt32) (input : Option Presentation) :
    let failure := presentationFailure (Workspace.backing s (15 + pre.toNat)) ticks input
    Workspace.withMemory a pre s c (publish a c ticks input) =
      some (Workspace.expected a pre.toNat
        (if failure.isSome then ReleasePublic.zero else publishedResult ticks input) failure.isSome) := by
  apply Workspace.withMemory_eq fits
  intro bytes _
  cases input with
  | none => rfl
  | some p => exact publish_eq a c ticks (some p) _ bytes _ false

theorem failure_bounds {w : DeclaredWorkspace.Workspace} {ticks : UInt32}
    {input : Option Presentation} {q : BatchCursor.Request}
    (failed : presentationFailure w ticks input = some q) :
    0 < q.bytes ∧ q.bytes ≤ 520000 ∧ w.malloc q.bytes = none := by
  simp only [presentationFailure,failedRequest,fundedRequest,bind,Option.bind_eq_some_iff] at failed
  obtain ⟨p,_,e,_,_,_,_,_,n,_,r,_,denied⟩ := failed
  unfold Machine.denied at denied
  cases check : ExecutionReads.permitted p.machine.host p.machine.schedule e r with
  | false => rw [check] at denied; cases denied
  | true =>
    rw [check] at denied
    exact PhysicalBody.denied_bounds (w := w) (program := e.decoded)
      (ticks := r.remaining.toNat) denied

theorem presentation_available {w : DeclaredWorkspace.Workspace} (ok : w.available)
    (ticks : UInt32) (input : Option Presentation) :
    presentationFailure w ticks input = none := by
  cases failed : presentationFailure w ticks input with
  | none => rfl
  | some q =>
    obtain ⟨lo,hi,null⟩ := failure_bounds failed
    obtain ⟨_,allocated⟩ := ok q.bytes hi lo
    rw [allocated] at null
    contradiction

end RegScript.CSource.Public
