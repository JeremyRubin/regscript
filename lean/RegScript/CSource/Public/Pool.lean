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
  layoutScratch : Driver.Scratch
  after : Nat → Workspace.Storage

def candidate (ctx : Context) (decode : ZstdTransport.Decoder)
    (tx : Host.Tx) (i : Nat) (witness : List Bytes) :=
  present ctx.order ctx.scratch ctx.layoutScratch
    (ReleaseTransport.authenticate decode) tx i.toUInt32 witness

/-- First denied request reachable in input order. An ordinary
rejection also stops the pass, so no later request is observable. -/
def denied (ctx : Context) (tx : Host.Tx) :
    Nat → List Input → UInt32 → Workspace → Option (Nat × BatchCursor.Request)
  | _, [], _, _ => none
  | i, .other _ :: tail, ticks, w => denied ctx tx (i+1) tail ticks w
  | i, .register witness :: tail, ticks, w =>
    let input := candidate ctx ZstdTransport.decode tx i witness
    match presentationFailure w ticks input with
    | some q => some (i,q)
    | none =>
      match Scheduled.verify tx i.toUInt32 witness ticks with
      | ⟨false,_,_⟩ => none
      | ⟨true,next,_⟩ => denied ctx tx (i+1) tail next (Workspace.backing (ctx.after i) w.residentSlots)

abbrev Receipts := Option (List Receipt × UInt32)

/-- Thread the fields returned by the actual pooled wrapper. A
rejection discards the transaction receipts and keeps the diagnostic. -/
noncomputable def run (a : Allocator) (c : Cleanup) (ctx : Context)
    (decode : ZstdTransport.Decoder) (tx : Host.Tx) (bytes : Nat) :
    Nat → List Input → UInt32 → Workspace → Store → Option (Result Receipts)
  | _, [], ticks, _, fields => some ⟨some ([],ticks),fields,[]⟩
  | i, .other _ :: tail, ticks, w, fields => run a c ctx decode tx bytes (i+1) tail ticks w fields
  | i, .register witness :: tail, ticks, w, fields => do
    let reply ← publish a c ticks (candidate ctx decode tx i witness) w bytes fields
    let ⟨true,next,r⟩ := reply.value | return ⟨none,reply.fields,reply.trace⟩
    let mem ← Workspace.resident (ctx.after i) reply.fields
    let rest ← run a c ctx decode tx bytes (i+1) tail next mem reply.fields
    return ⟨rest.value.map (fun (rs,t) => (r :: rs,t)),rest.fields,reply.trace ++ rest.trace⟩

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
    scheduled_result _ _ _ _ _ _ _ _
  have reset : (if input.isSome then failure else false) = failure := by
    unfold failure
    cases input <;> rfl
  dsimp only at h
  rw [value,reset] at h
  exact h

theorem run_eq (a : Allocator) (c : Cleanup) (ctx : Context) (tx : Host.Tx)
    (bytes slots i : Nat) (inputs : List Input) (ticks : UInt32) (w : Workspace)
    (size : w.residentSlots = slots) :
    let failed := (denied ctx tx i inputs ticks w).isSome
    run a c ctx ZstdTransport.decode tx bytes i inputs ticks w (Workspace.initialFields slots) =
      some ⟨if failed then none else ReleasePool.run Scheduled.verify tx i inputs ticks,
        Workspace.finalFields failed slots,[]⟩ := by
  induction inputs generalizing i ticks w with
  | nil => rfl
  | cons input tail ih =>
    cases input with
    | other => exact ih (i+1) ticks w size
    | register witness =>
      dsimp only
      rw [run,denied,step a c ctx tx bytes slots i witness ticks w]
      cases presentationFailure w ticks (candidate ctx ZstdTransport.decode tx i witness) with
      | some => rfl
      | none =>
        rw [ReleasePool.run]
        cases Scheduled.verify tx i.toUInt32 witness ticks with
        | mk ok next r =>
          cases ok with
          | false => rfl
          | true =>
            simp only [Option.isSome_none,Bool.false_eq_true,if_false,bind,Option.bind_some,
              Workspace.finalFields,Workspace.resident_eq,size,ih (i+1) next (Workspace.backing (ctx.after i) slots) rfl]
            split <;> cases ReleasePool.run Scheduled.verify tx (i+1) tail next <;> rfl


/-- The reported input belongs to this pass, and the request at that
input is a positive byte count within the verifier's storage limit. -/
theorem denied_bounds {ctx : Context} {tx : Host.Tx} {i : Nat} {inputs : List Input}
    {ticks : UInt32} {w : Workspace} {j : Nat} {q : BatchCursor.Request}
    (failed : denied ctx tx i inputs ticks w = some (j,q)) :
    i ≤ j ∧ j < i + inputs.length ∧ 0 < q.bytes ∧ q.bytes ≤ 520000 ∧
      (w.malloc q.bytes = none ∨ ∃ k, i ≤ k ∧ k < j ∧ (ctx.after k).malloc q.bytes = none) := by
  induction inputs generalizing i ticks w with
  | nil => cases failed
  | cons input tail ih =>
    have later {t : UInt32} {v : Workspace}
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
