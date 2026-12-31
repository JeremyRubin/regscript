import RegScript.Nano.Symbolic.Backend
import RegScript.Nano.Symbolic.PredicateBit

namespace RegScript.NanoBase.Symbolic.Packed
open Std.Tactic.BVDecide ShaMessage ReleaseControl

private def result : Option σ → Paths σ
  | none => .reject
  | some s => .done s

private theorem result_eq (env : BVExpr.Assignment) (o : Option σ) :
    Option.Rel Eq ((result o).eval env) o := by
  cases o with
  | none => exact .none
  | some _ => exact .some rfl

/-- Use the packed operations on concrete words while retaining the
scalar compiler's calling convention, register loads and cost checks. -/
private def services (env : BVExpr.Assignment) (e : Effects σ) : Calls.Services σ where
  debit k s := result (e.debit k s)
  dispatch := e.dispatch
  move := e.move
  peek id age s := (e.peek id age s).map (List.map literal)
  write dst v s := result (e.write dst (readValue env v) s)
  restore := e.restore

private theorem services_eq (env : BVExpr.Assignment) (e : Effects σ) :
    Calls.Correct env Eq (services env e) e := by
  refine ⟨fun _ _ _ h => h ▸ result_eq _ _, fun _ _ h => congrArg e.dispatch h,
    ?_, ?_, fun _ _ _ _ h => h ▸ result_eq _ _, ?_⟩
  · rintro sel n s _ rfl
    simp only [services]
    cases e.move sel n s with
    | none => exact .none
    | some _ => exact .some ⟨rfl,rfl⟩
  · rintro id age s _ rfl
    simp [services, Option.map_map, Function.comp_def, literal_eq]
  · rintro mask _ _ _ _ rfl rfl
    rfl

private def source (e : Effects σ) (os : List Nat) (sel : UInt8) (s : σ) : Paths (Value × σ) :=
  result ((e.source os sel s).map fun (v,t) => (v.map literal,t))

private def branch (env : BVExpr.Assignment) (p : Predicate) :=
  ((Circuit.wordProgram (predicateBit p)).compute env).getLsbD 0

private theorem branch_eq (env : BVExpr.Assignment) (p : Predicate) :
    branch env p = p.eval env := by
  rw [branch, Circuit.compute_eq]
  exact predicateBit_eq env p

private def select (env : BVExpr.Assignment) : Control.Join σ :=
  fun _ _ p yes no => if branch env p then yes () else no ()

private def compiler (env : BVExpr.Assignment) (e : Effects σ) (d : Directory) : Control.Compiler σ :=
  Calls.compiler d (services env e) (source e)
    (fun os dst kind id age s => result (e.bank os dst kind id age s))
    (fun os pc h args s => result (e.ordinary os pc h args s))
    (select env)

theorem compiler_eq (env : BVExpr.Assignment) (e : Effects σ) (d : Directory) :
    Control.Correct env Eq (compiler env e d) (e.located d) := by
  refine Calls.compiler_correct d (services_eq env e) _ _ _ ?_ ?_ ?_ ?_
  · rintro os sel s _ rfl
    unfold source
    cases e.source os sel s with
    | none => exact .none
    | some v => exact .some ⟨literal_eq _ _,rfl⟩
  · rintro os dst kind id age s _ rfl
    exact result_eq _ _
  · rintro os pc h args s _ rfl
    exact result_eq _ _
  · intro rest v p yes no t h
    rw [select, branch_eq]
    rw [Paths.eval] at h
    split <;> rename_i b <;> simpa [b] using h

def backend (e : ReleaseMachine.Host → Effects ReleaseMachine.State) (w : Vector UInt8 n) :
    Program.Backend ReleaseMachine.State where
  compiler host d := compiler (assignment w) (e host) d
  start d _ k := Program.initial d w.toList k
  exhausted s := .const s.stream.isEmpty

theorem backend_eq (e : ReleaseMachine.Host → Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host) (w : Vector UInt8 n) :
    Program.Correct (backend e w) e host w Eq :=
  ⟨fun d => compiler_eq (assignment w) _ d, fun _ _ => rfl, fun _ _ h => h ▸ rfl⟩

end RegScript.NanoBase.Symbolic.Packed
