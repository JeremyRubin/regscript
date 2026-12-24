import RegScript.ExecutionReads

/-! BATCH reads its opcode once and streams each record before its
routine runs. The terminator is read only after the final return. -/
namespace RegScript.ExecutionReads
open ReleaseBatch

abbrev Call (σ : Type) := Nat → σ → Run σ

def visitRecords (e : Effects σ) (call : Call σ)
    (arities banks : Bytes) (limit : Nat) : Nat → Bytes → σ → Run σ
  | _, [], _ | 0, _::_, _ => original none
  | fuel+1, id::bs, s => do
    let start := limit - (id::bs).length
    if id = 255 then
      read start 1
      return s
    let (c, tail) ← original (record arities banks.length (id::bs))
    read start ((id::bs).length - tail.length)
    let paid ← original (e.debit 1 s)
    let working ← original (loadArgs e banks c.arguments 0 (e.dispatch paid))
    let result ← call c.id working
    visitRecords e call arities banks limit fuel tail result

/-- The limit is the end of the original range. The bytes after the
terminator belong to subsequent instructions and stay unread. -/
def batch (e : Effects σ) (call : Call σ) (arities banks : Bytes)
    (start : Nat) (args : Bytes) (s : σ) : Run σ := do
  read start 1
  visitRecords e call arities banks (start + 1 + args.length) args.length args s

variable {e : Effects σ} {call : Call σ}

private theorem visit_cons (e : Effects σ) (banks : Bytes)
    (c : ReleaseBatch.Call) (cs : List ReleaseBatch.Call) (s : σ) :
    visit e banks (c::cs) s = (do
      let paid ← e.debit 1 s
      let working ← loadArgs e banks c.arguments 0 (e.dispatch paid)
      let result ← e.call c.id working
      visit e banks cs result) := by
  simp only [visit, invoke, bind, Option.bind_assoc]

theorem visit_projects
    (calls : ∀ id st, Projects (call id st) (e.call id st))
    (arities banks : Bytes) (marker : Nat → Bool) (limit fuel : Nat)
    (wire rest : Bytes) (cs : List ReleaseBatch.Call) (s : σ)
    (parsed : records arities banks.length marker fuel wire = some (.parsed cs rest)) :
    Projects (visitRecords e call arities banks limit fuel wire s) (visit e banks cs s) := by
  induction fuel generalizing wire cs s with
  | zero => cases wire <;> contradiction
  | succ fuel ih =>
    cases wire with
    | nil => contradiction
    | cons id bs =>
      rw [records] at parsed
      split at parsed
      · rename_i last
        cases parsed
        rw [visitRecords, if_pos last]
        apply Projects.bind (Projects.step _ _) (y := fun _ => some s)
        exact fun _ _ => Projects.ret _
      rename_i more
      simp only [bind,Option.bind_eq_some_iff,Prod.exists] at parsed
      obtain ⟨c,tail,recordOk,done⟩ := parsed
      split at done
      · cases done
      obtain ⟨result,tailOk,hit⟩ := Option.bind_eq_some_iff.mp done
      cases result with
      | marker => cases hit
      | parsed cs suffix =>
        cases hit
        rw [visit_cons,visitRecords,if_neg more,recordOk]
        apply Projects.bind (Projects.lift (some (c,tail))) (y := fun _ => _)
        intro pair eq
        cases eq
        apply Projects.bind (Projects.step _ _) (y := fun _ => _)
        intro _ _
        refine Projects.bind (Projects.lift _) ?_
        intro paid _
        refine Projects.bind (Projects.lift _) ?_
        intro working _
        exact (calls _ _).bind (fun _ _ => ih _ _ _ tailOk)

theorem batch_projects
    (calls : ∀ id st, Projects (call id st) (e.call id st))
    (arities banks : Bytes) (marker : Nat → Bool) (start : Nat)
    (args rest : Bytes) (b : Batch) (s : σ)
    (parsed : ReleaseBatch.read arities banks marker args = some (.parsed b rest)) :
    Projects (batch e call arities banks start args s) (execute e b s) := by
  obtain ⟨rfl,rfl,_,done⟩ := read_records parsed
  apply Projects.bind (Projects.step _ _) (y := fun _ => _)
  exact fun _ _ => visit_projects calls _ _ _ _ _ _ _ _ _ done

end RegScript.ExecutionReads
