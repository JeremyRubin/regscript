import RegScript.CSource.Public.Presentation
import RegScript.ScheduledPool

namespace RegScript.CSource.Public.Pool
open PooledEntry (Receipt)
open ReleasePool (Input)
open Workspace (Allocator Cleanup Store Result)
open DeclaredWorkspace (Workspace)

/-- Between participating spends the caller can supply arbitrary
payload contents and new allocator replies. The control fields still
belong to the same workspace. -/
structure Context where
  order : BatchCursor.Order
  scratch : Driver.Scratch
  after : Nat → Workspace.Storage

def candidate (ctx : Context) (decode : ZstdTransport.Decoder)
    (tx : Host.Tx) (i : Nat) (witness : List Bytes) :=
  present ctx.order ctx.scratch
    (ReleaseTransport.authenticate decode) tx i.toUInt32 witness

/-- First denied request reachable in input order. An ordinary
rejection also stops the pass, so no later request is observable. -/
def denied (ctx : Context) (tx : Host.Tx) :
    Nat → List Input → List Nat → Workspace → Option (Nat × BatchCursor.Request)
  | i, .other _ :: tail, units, w => denied ctx tx (i+1) tail units w
  | i, .register witness :: tail, cu :: units, w =>
    let input := candidate ctx ZstdTransport.decode tx i witness
    let ticks := (4 * cu).toUInt32
    match presentationFailure w ticks input with
    | some q => some (i,q)
    | none =>
      match Scheduled.verify tx i.toUInt32 witness ticks with
      | ⟨false,_,_⟩ => none
      | ⟨true,_,_⟩ => denied ctx tx (i+1) tail units (Workspace.backing (ctx.after i) w.residentSlots)
  | _, _, _, _ => none

abbrev Receipts := Option (List Receipt)

/-- Thread the workspace fields. Each call receives its own allowance.
Rejection discards all receipts and keeps the diagnostic. -/
noncomputable def run (a : Allocator) (c : Cleanup) (ctx : Context)
    (decode : ZstdTransport.Decoder) (tx : Host.Tx) (bytes : Nat) :
    Nat → List Input → List Nat → Workspace → Store → Option (Result Receipts)
  | _, [], [], _, fields => some ⟨some [],fields,[]⟩
  | i, .other _ :: tail, units, w, fields => run a c ctx decode tx bytes (i+1) tail units w fields
  | i, .register witness :: tail, cu :: units, w, fields => do
    let reply ← publish a c (4 * cu).toUInt32 (candidate ctx decode tx i witness) w bytes fields
    let ⟨true,_,r⟩ := reply.value | return ⟨none,reply.fields,reply.trace⟩
    let mem ← Workspace.resident (ctx.after i) reply.fields
    let rest ← run a c ctx decode tx bytes (i+1) tail units mem reply.fields
    return ⟨rest.value.map (r :: ·),rest.fields,reply.trace ++ rest.trace⟩
  | _, _, _, _, fields => some ⟨none,fields,[]⟩

theorem step (a : Allocator) (c : Cleanup) (ctx : Context) (tx : Host.Tx)
    (bytes slots i : Nat) (witness : List Bytes) (ticks : UInt32) (w : Workspace) :
    let input := candidate ctx ZstdTransport.decode tx i witness
    let failure := (presentationFailure w ticks input).isSome
    publish a c ticks input w bytes (Workspace.initialFields slots) =
      some ⟨if failure then ReleasePublic.zero else Scheduled.verify tx i.toUInt32 witness ticks,
        Workspace.finalFields failure slots,[]⟩ := by
  intro input failure
  have h := publish_eq a c ticks input w bytes slots false
  have value : publishedResult ticks input = Scheduled.verify tx i.toUInt32 witness ticks :=
    scheduled_result _ _ _ _ _ _ _
  have reset : (if input.isSome then failure else false) = failure := by
    unfold failure
    cases input <;> rfl
  dsimp only at h
  rw [value,reset] at h
  exact h

theorem run_eq (a : Allocator) (c : Cleanup) (ctx : Context) (tx : Host.Tx)
    (bytes slots i : Nat) (inputs : List Input) (units : List Nat) (w : Workspace)
    (size : w.residentSlots = slots) :
    let failed := (denied ctx tx i inputs units w).isSome
    run a c ctx ZstdTransport.decode tx bytes i inputs units w (Workspace.initialFields slots) =
      some ⟨if failed then none else ReleasePool.run Scheduled.verify tx i inputs units,
        Workspace.finalFields failed slots,[]⟩ := by
  induction inputs generalizing i units w with
  | nil => cases units <;> rfl
  | cons input tail ih =>
    cases input with
    | other => exact ih (i+1) units w size
    | register witness =>
      cases units with
      | nil => rfl
      | cons cu units =>
        dsimp only
        rw [run,denied,step a c ctx tx bytes slots i witness (4 * cu).toUInt32 w]
        cases presentationFailure w (4 * cu).toUInt32 (candidate ctx ZstdTransport.decode tx i witness) with
        | some => rfl
        | none =>
          rw [ReleasePool.run]
          cases Scheduled.verify tx i.toUInt32 witness (4 * cu).toUInt32 with
          | mk ok next r =>
            cases ok with
            | false => rfl
            | true =>
              simp only [Option.isSome_none,Bool.false_eq_true,if_false,bind,Option.bind_some,
                Workspace.finalFields,Workspace.resident_eq,size,ih (i+1) units (Workspace.backing (ctx.after i) slots) rfl]
              split <;> cases ReleasePool.run Scheduled.verify tx (i+1) tail units <;> rfl


/-- The reported input belongs to this pass, and the request at that
input is a positive byte count within the verifier's storage limit. -/
theorem denied_bounds {ctx : Context} {tx : Host.Tx} {i : Nat} {inputs : List Input}
    {units : List Nat} {w : Workspace} {j : Nat} {q : BatchCursor.Request}
    (failed : denied ctx tx i inputs units w = some (j,q)) :
    i ≤ j ∧ j < i + inputs.length ∧ 0 < q.bytes ∧ q.bytes ≤ 520000 ∧
      (w.malloc q.bytes = none ∨ ∃ k, i ≤ k ∧ k < j ∧ (ctx.after k).malloc q.bytes = none) := by
  induction inputs generalizing i units w with
  | nil => cases units <;> cases failed
  | cons input tail ih =>
    have later {t : List Nat} {v : Workspace}
        (reply : denied ctx tx (i+1) tail t v = some (j,q))
        (origin : v = w ∨ v = Workspace.backing (ctx.after i) w.residentSlots) :
        i ≤ j ∧ j < i + (input :: tail).length ∧ 0 < q.bytes ∧ q.bytes ≤ 520000 ∧
        (w.malloc q.bytes = none ∨ ∃ k, i ≤ k ∧ k < j ∧ (ctx.after k).malloc q.bytes = none) := by
      obtain ⟨lo,hi,pos,bound,missing⟩ := ih reply
      rw [List.length_cons]
      refine ⟨by omega,by omega,pos,bound,?_⟩
      rcases missing with null | ⟨k,l,h,null⟩
      · rcases origin with rfl | rfl
        · exact .inl null
        · exact .inr ⟨i,Nat.le_refl _,lo,null⟩
      · exact .inr ⟨k,by omega,h,null⟩
    cases input with
    | other => exact later failed (.inl rfl)
    | register witness =>
      cases units with
      | nil => contradiction
      | cons cu units =>
        rw [denied] at failed
        split at failed
        · rename_i got
          cases failed
          obtain ⟨pos,bound,null⟩ := failure_bounds got
          exact ⟨Nat.le_refl _,by simp,pos,bound,.inl null⟩
        · split at failed
          · contradiction
          · exact later failed (.inr rfl)

end RegScript.CSource.Public.Pool
