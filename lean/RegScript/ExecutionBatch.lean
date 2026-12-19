import RegScript.ExecutionReads

/-! BATCH reads its header once and replays the invocation records at
their original addresses on every visit. The routine runs before the
next record is read, and returns with the same global frontier. -/
namespace RegScript.ExecutionReads
open ReleaseBatch

abbrev Call (σ : Type) := Nat → Nat → σ → Run σ

private def bindArgs (e : Effects σ) (banks : Bytes) (c : ReleaseBatch.Call)
    (ages : List Nat) (s : σ) := do
  let paid ← e.debit 1 s
  loadArgs e banks c.arguments 0 ages (e.dispatch paid)

def visitRecords (watch : Reader) (e : Effects σ) (call : Call σ)
    (arities banks : Bytes) (ordinal limit : Nat) :
    Nat → Bytes → List Nat → σ → Run σ
  | _, [], _, s => pure s
  | 0, _::_, _, _ => original none
  | fuel+1, b::bs, ages, s => do
    let (c, tail) ← original (record arities banks.length (b::bs))
    read watch (limit - (b::bs).length) ((b::bs).length - tail.length)
    let (next, s) ← original (bindArgs e banks c ages s)
    let s ← call c.id ordinal s
    visitRecords watch e call arities banks ordinal limit fuel tail next s

def repeatRecords (watch : Reader) (e : Effects σ) (call : Call σ)
    (raw : Raw) (limit : Nat) (s : σ) : Run σ := do
  let paid ← original (e.debit ((raw.arities.length+raw.banks.length+7)/8) s)
  (List.range raw.visits).foldlM (fun st ord => do
    let reset ← original (e.debit ((4*raw.banks.length+7)/8) st)
    visitRecords watch e call raw.arities raw.banks ord limit raw.payload.length raw.payload
      (List.replicate raw.banks.length 0) reset) paid

/-- start is the absolute instruction address, width includes both
opcode bytes and the complete payload. -/
def batch (watch : Reader) (e : Effects σ) (call : Call σ)
    (routines start width : Nat) (args : Bytes) (s : σ) : Run σ := do
  let (raw, _) ← original (readRaw routines args)
  read watch start (width - raw.payload.length)
  repeatRecords watch e call raw (start + width) s

variable {watch : Reader} {fail : Prop} {e : Effects σ} {call : Call σ}

private theorem visit_cons (e : Effects σ) (banks : Bytes) (ord : Nat)
    (c : ReleaseBatch.Call) (cs : List ReleaseBatch.Call) (ages : List Nat) (s : σ) :
    visit e banks ord (c::cs) ages s = (do
      let (next, s) ← bindArgs e banks c ages s
      let s ← e.call c.id ord s
      visit e banks ord cs next s) := by
  simp only [visit, invoke, bindArgs, bind, Option.bind_assoc]
  cases e.debit 1 s with
  | none => rfl
  | some paid => cases loadArgs e banks c.arguments 0 ages (e.dispatch paid) <;> rfl

theorem visit_projects (ok : Reads fail watch)
    (calls : ∀ id ord st, Projects fail (call id ord st) (e.call id ord st))
    (arities banks : Bytes) (ord limit fuel : Nat) (wire : Bytes) (cs : List ReleaseBatch.Call)
    (ages : List Nat) (s : σ) (parsed : records arities banks.length fuel wire = some cs) :
    Projects fail (visitRecords watch e call arities banks ord limit fuel wire ages s)
      (visit e banks ord cs ages s) := by
  induction fuel generalizing wire cs ages s with
  | zero =>
    cases wire with
    | nil => cases parsed; exact .ret _
    | cons => contradiction
  | succ fuel ih =>
    cases wire with
    | nil => cases parsed; exact .ret _
    | cons b bs =>
      rw [records] at parsed
      simp only [bind, Option.bind_eq_some_iff, Prod.exists, pure, Option.some.injEq] at parsed
      obtain ⟨c, tail, recordOk, rest, tailOk, rfl⟩ := parsed
      rw [visit_cons, visitRecords, recordOk]
      apply Projects.bind (Projects.lift (some (c,tail))) (y := fun _ => _)
      intro pair eq
      cases eq
      apply Projects.bind (ok.step _ _) (y := fun _ => _)
      intro _ _
      refine Projects.bind (Projects.lift _) ?_
      rintro ⟨next,u⟩ _
      exact (calls _ _ _).bind (fun _ _ => ih _ _ next _ tailOk)

private theorem repeat_projects (ok : Reads fail watch)
    (calls : ∀ id ord st, Projects fail (call id ord st) (e.call id ord st))
    (raw : Raw) (limit : Nat) (cs : List ReleaseBatch.Call) (s : σ)
    (parsed : records raw.arities raw.banks.length raw.payload.length raw.payload = some cs) :
    Projects fail (repeatRecords watch e call raw limit s)
      (execute e ⟨raw.visits,raw.banks,raw.arities,cs⟩ s) := by
  unfold repeatRecords execute
  refine Projects.bind (Projects.lift _) (fun _ _ => Projects.fold ?_ _ _)
  intro st ord
  exact Projects.bind (Projects.lift _) (fun _ _ => visit_projects ok calls _ _ _ _ _ _ _ _ _ parsed)

theorem batch_projects (ok : Reads fail watch)
    (calls : ∀ id ord st, Projects fail (call id ord st) (e.call id ord st))
    (routines banks free start width : Nat) (args rest : Bytes) (b : Batch) (s : σ)
    (parsed : ReleaseBatch.read routines banks free args = some (b,rest)) :
    Projects fail (batch watch e call routines start width args s) (execute e b s) := by
  simp only [ReleaseBatch.read, Raw.decode, bind, Option.bind_eq_some_iff,
    Prod.exists, pure, Option.some.injEq, Prod.mk.injEq] at parsed
  obtain ⟨raw, _, got, _, ⟨_,_,_,_,_,_,cs,done,rfl⟩,rfl,_⟩ := parsed
  rw [batch, got]
  apply Projects.bind (Projects.lift _) (y := fun _ => _)
  intro _ eq
  cases eq
  apply Projects.bind (ok.step _ _) (y := fun _ => _)
  exact fun _ _ => repeat_projects ok calls raw (start+width) cs s done

end RegScript.ExecutionReads
