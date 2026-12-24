import RegScript.ReleaseControl
import RegScript.BatchProjection

namespace RegScript.ReleaseControl
open RegScript.Projection

/-- Pointwise simulation for physical services, consumed by the control
walker for arbitrary callers, control arms and iteration counts. -/
structure Projects (view : σ → τ) (p : Effects σ) (q : Effects τ) : Prop where
  debit : ∀ n s,(p.debit n s).map view = q.debit n (view s)
  dispatch : ∀ s,view (p.dispatch s) = q.dispatch (view s)
  source : ∀ ords sel s,(p.source ords sel s).map (pair view) = q.source ords sel (view s)
  write : ∀ dst v s,(p.write dst v s).map view = q.write dst v (view s)
  peek : ∀ id age s,p.peek id age s = q.peek id age (view s)
  ordinary : ∀ ords off h args s,(p.ordinary ords off h args s).map view = q.ordinary ords off h args (view s)
  bank : ∀ ords dst k id age s,(p.bank ords dst k id age s).map view = q.bank ords dst k id age (view s)

  routine : ∀ id ords off h args s, (p.routineOrdinary id ords off h args s).map view =
    q.routineOrdinary id ords off h args (view s)
  move : ∀ selector n s,(p.move selector n s).map (pair view) = q.move selector n (view s)
  restore : ∀ mask saved result, view (p.restore mask saved result) =
    q.restore mask (view saved) (view result)

theorem Projects.callee {view : σ → τ} {p : Effects σ} {q : Effects τ}
    (eq : Projects view p q) (id : Nat) : Projects view (p.callee id) (q.callee id) :=
  ⟨eq.debit,eq.dispatch,eq.source,eq.write,eq.peek,eq.routine id,eq.bank,eq.routine,eq.move,eq.restore⟩

theorem Projects.located {view : σ → τ} {p : Effects σ} {q : Effects τ}
    (eq : Projects view p q) (d : Directory) : Projects view (p.located d) (q.located d) :=
  ⟨eq.debit,eq.dispatch,eq.source,eq.write,eq.peek,fun _ _ => eq.ordinary _ _,eq.bank,
    fun _ _ _ => eq.ordinary _ _,eq.move,eq.restore⟩

def ProjectsCall (view : σ → τ) (a : Invoke σ) (b : Invoke τ) :=
  ∀ ords ifs id s,(a ords ifs id s).map view = b ords ifs id (view s)

variable {view : σ → τ} {p : Effects σ} {q : Effects τ} {a : Invoke σ} {b : Invoke τ}
    (rel : Projects view p q) (call : ProjectsCall view a b)
include rel call

private theorem atom_project (ords : List Nat) (ifs off : Nat) (s : σ) (inst : Atom) :
    (runAtom p a ords ifs off s inst).map view = runAtom q b ords ifs off (view s) inst := by
  have services : ReleaseBatch.Projection view (callEffects p a ords ifs) (callEffects q b ords ifs) :=
    ⟨rel.debit,rel.move,rel.peek,rel.write,rel.dispatch,call ords ifs⟩
  cases inst with
  | ordinary => apply rel.ordinary
  | bank => apply rel.bank
  | call direct =>
    unfold runAtom runDirect
    apply bindMap view _ (ReleaseBatch.project_args services _ _ _ s)
    intro working
    apply bindMap view _ (call ords ifs direct.target.id working)
    intro result
    cases direct.restore with
    | none => rfl
    | some mask => exact congrArg some (rel.restore mask s result)
  | batch batch => exact ReleaseBatch.project_execute services batch s

-- The mutually recursive list case uses both hypotheses through instr_project.
set_option linter.unusedSectionVars false in
mutual
  theorem instr_project (ords : List Nat) (ifs : Nat) (s : σ) (i : Instr) :
      (execInstr p a ords ifs s i).map view = execInstr q b ords ifs (view s) i := by
    rw [execInstr,execInstr]
    apply bindMap view _ (rel.debit 1 s)
    intro next
    rw [←rel.dispatch]
    cases i with
    | atom off atom => exact atom_project rel call ords ifs off (p.dispatch next) atom
    | branch sel yes no =>
      apply bindMap (pair view) _ (rel.source _ _ _)
      rintro ⟨v,st⟩
      cases test : branchTruth sel v with
      | none => simp [pair, test]
      | some b => cases b <;> simp [pair, test, list_project]
    | loop last size body =>
      by_cases ok : 0 < size
      · simp only [guard,ok,if_true,bind,pure,Option.bind_some]
        apply bindMap view _ (rel.debit _ _)
        intro charged
        exact fold view _ _ (fun st ord => list_project (ord::ords) ifs st body) _ charged
      · simp [guard,ok,failure,bind]

  theorem list_project (ords : List Nat) (ifs : Nat) (s : σ) (xs : List Instr) :
      (execList p a ords ifs s xs).map view = execList q b ords ifs (view s) xs := by
    cases xs with
    | nil => rfl
    | cons i is =>
      exact bindMap view _ (instr_project ords ifs s i)
        (fun next => list_project ords ifs next is)
end

end RegScript.ReleaseControl
