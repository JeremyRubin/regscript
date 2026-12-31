import RegScript.Nano.Symbolic.Paths

namespace RegScript.NanoBase.Symbolic.Control
open Std.Tactic.BVDecide ReleaseControl

abbrev Call (σ : Type) := List Nat → Nat → Nat → σ → Paths σ

/-- A join sees a terminal suffix only at the top level. Nested blocks,
loops and callees still have work outside their local instruction list.
The branches are delayed so concrete execution can take one arm while
symbolic execution can merge the computed states, including failure. -/
abbrev Join (σ : Type) :=
  List Instr → Value → Predicate → (Unit → Paths σ) → (Unit → Paths σ) → Paths σ

def Joins (env : BVExpr.Assignment) (R : σ → τ → Prop) (join : Join σ) :=
  ∀ rest v p (yes no : Unit → Paths σ) t, Option.Rel R ((Paths.split p (yes ()) (no ())).eval env) t →
    Option.Rel R ((join rest v p yes no).eval env) t

structure Compiler (σ : Type) where
  join : Join σ
  debit : Nat → σ → Paths σ
  dispatch : σ → σ
  source : List Nat → UInt8 → σ → Paths (Value × σ)
  atom : Call σ → List Nat → Nat → Nat → σ → Atom → Paths σ
  routine : Nat → Call σ → List Nat → Nat → Nat → σ → Atom → Paths σ

def Compiler.callee (c : Compiler σ) (id : Nat) :=
  {c with atom := c.routine id, join := fun _ => c.join []}

mutual
  def instruction (c : Compiler σ) (call : Call σ) (os : List Nat) (depth : Nat)
      (s : σ) (rest : List Instr) (i : Instr) : Paths σ := do
    let s := c.dispatch (← c.debit 1 s)
    match i with
    | .atom offset a => c.atom call os depth offset s a
    | .branch sel yes no =>
      let (v,t) ← c.source os sel s
      match condition sel v with
      | none => .reject
      | some p =>
        c.join (if depth = 0 ∧ os = [] then rest else []) v p
          (fun _ => block c call os (depth+1) t yes) (fun _ => block c call os (depth+1) t no)
    | .loop last size body =>
      if size = 0 then .reject else do
        let t ← c.debit ((size+7)/8) s
        (List.range (last.toNat+1)).foldlM (fun u ord =>
          block c call (ord::os) depth u body) t
  def block (c : Compiler σ) (call : Call σ) (os : List Nat) (depth : Nat) :
      σ → List Instr → Paths σ
    | s, [] => .done s
    | s, i::is => do block c call os depth (← instruction c call os depth s is i) is
end

def Calls (env : BVExpr.Assignment) (R : σ → τ → Prop) (call : Call σ) (invoke : Invoke τ) :=
  ∀ os depth id s t, R s t → Option.Rel R ((call os depth id s).eval env) (invoke os depth id t)

def Atoms (env : BVExpr.Assignment) (R : σ → τ → Prop)
    (handler : Call σ → List Nat → Nat → Nat → σ → Atom → Paths σ) (e : Effects τ) :=
  ∀ call invoke, Calls env R call invoke → ∀ os depth offset s t a, R s t →
    Option.Rel R ((handler call os depth offset s a).eval env)
      (runAtom e invoke os depth offset t a)

structure Correct (env : BVExpr.Assignment) (R : σ → τ → Prop)
    (c : Compiler σ) (e : Effects τ) : Prop where
  join : Joins env R c.join
  debit : ∀ k s t, R s t → Option.Rel R ((c.debit k s).eval env) (e.debit k t)
  dispatch : ∀ s t, R s t → R (c.dispatch s) (e.dispatch t)
  source : ∀ os sel s t, R s t →
    Option.Rel (fun a b => readValue env a.1 = b.1 ∧ R a.2 b.2)
      ((c.source os sel s).eval env) (e.source os sel t)
  atom : Atoms env R c.atom e
  routine : ∀ id, Atoms env R (c.routine id) (e.callee id)

variable {env : BVExpr.Assignment} {R : σ → τ → Prop} {c : Compiler σ}
  {e : Effects τ} {call : Call σ} {invoke : Invoke τ}

theorem fold (f : σ → Nat → Paths σ) (g : τ → Nat → Option τ)
    (step : ∀ i s t, R s t → Option.Rel R ((f s i).eval env) (g t i))
    (is : List Nat) (s : σ) (t : τ) (input : R s t) :
    Option.Rel R ((is.foldlM f s).eval env) (is.foldlM g t) := by
  induction is generalizing s t with
  | nil => exact .some input
  | cons i is ih =>
    rw [List.foldlM_cons,List.foldlM_cons]
    exact Paths.bind_rel (step i s t input) (fun x y h => ih x y h)

mutual
  theorem instruction_correct (ok : Correct env R c e) (calls : Calls env R call invoke)
      (os : List Nat) (depth : Nat) (s : σ) (t : τ) (input : R s t) (rest : List Instr) (i : Instr) :
      Option.Rel R ((instruction c call os depth s rest i).eval env)
        (execInstr e invoke os depth t i) := by
    rw [instruction,execInstr]
    apply Paths.bind_rel (ok.debit 1 s t input)
    intro u v h
    have paid := ok.dispatch u v h
    cases i with
    | atom offset a => exact ok.atom call invoke calls os depth offset _ _ a paid
    | branch sel yes no =>
      apply Paths.bind_rel (ok.source os sel _ _ paid)
      rintro ⟨a,x⟩ ⟨b,y⟩ ⟨eq,hxy⟩
      change readValue env a = b at eq
      subst b
      dsimp only
      rw [← condition_eq]
      cases condition sel a with
      | none => exact .none
      | some p =>
        apply ok.join
        simp only [Paths.eval,Option.map_some,bind,Option.bind_some]
        split
        · exact block_correct ok calls os (depth+1) x y hxy yes
        · exact block_correct ok calls os (depth+1) x y hxy no
    | loop last size body =>
      by_cases zero : size = 0
      · subst size; exact .none
      simp only [zero,↓reduceIte,guard,if_pos (Nat.pos_of_ne_zero zero)]
      apply Paths.bind_rel (ok.debit ((size+7)/8) _ _ paid)
      intro x y hxy
      exact fold _ _ (fun i a b hab => block_correct ok calls (i::os) depth a b hab body)
        _ x y hxy
  theorem block_correct (ok : Correct env R c e) (calls : Calls env R call invoke)
      (os : List Nat) (depth : Nat) (s : σ) (t : τ) (input : R s t) (is : List Instr) :
      Option.Rel R ((block c call os depth s is).eval env)
        (execList e invoke os depth t is) := by
    cases is with
    | nil => exact .some input
    | cons i is =>
      rw [block,execList]
      exact Paths.bind_rel (instruction_correct ok calls os depth s t input is i)
        (fun x y h => block_correct ok calls os depth x y h is)
end

def invokeFuel (c : Compiler σ) (defs : List Routine) : Nat → Call σ
  | 0, _, _, _, _ => .reject
  | fuel+1, os, depth, id, s =>
    match defs[id]? with
    | none => .reject
    | some r =>
      if r.peak.loops + os.length ≤ RoutineDepth.repeatLimit ∧
          r.peak.branches + depth ≤ RoutineDepth.conditionalLimit then
        block (c.callee id) (invokeFuel c defs fuel) os depth s r.code
      else .reject

theorem invoke_correct (ok : Correct env R c e) (defs : List Routine) (fuel : Nat) :
    Calls env R (invokeFuel c defs fuel) (ReleaseControl.invokeFuel e defs fuel) := by
  induction fuel with
  | zero => intro os depth id s t h; exact .none
  | succ fuel ih =>
    intro os depth id s t h
    rw [invokeFuel,ReleaseControl.invokeFuel]
    cases defs[id]? with
    | none => exact .none
    | some r =>
      simp only [bind,Option.bind_some,guard]
      split
      · have callee : Correct env R (c.callee id) (e.callee id) :=
          ⟨fun _ => ok.join [],ok.debit,ok.dispatch,ok.source,ok.routine id,ok.routine⟩
        exact block_correct callee ih os depth s t h r.code
      · exact .none

/-- Compile a scanned main body with the same call fuel as the release
interpreter. The final predicate can enforce witness exhaustion. -/
def program (c : Compiler σ) (defs : List Routine) (main : List Instr)
    (start : σ) (post : σ → Predicate) : Predicate :=
  Paths.accept post (block c (invokeFuel c defs defs.length) [] 0 start main)

theorem program_eq (ok : Correct env R c e) (defs : List Routine) (main : List Instr)
    (s : σ) (t : τ) (initial : R s t) (post : σ → Predicate) (test : τ → Bool)
    (final : ∀ x y, R x y → (post x).eval env = test y) :
    (program c defs main s post).eval env =
      ((execList e (ReleaseControl.invoke e defs) [] 0 t main).map test).getD false := by
  unfold program ReleaseControl.invoke
  rw [Paths.accept_eq]
  have result := block_correct ok (invoke_correct ok defs defs.length) [] 0 s t initial main
  generalize (block c _ [] 0 s main).eval env = left at result ⊢
  generalize execList e _ [] 0 t main = right at result ⊢
  cases result with
  | none => rfl
  | some h => exact final _ _ h

theorem rows_eq (ok : Correct env R c e) (defs : List Routine) (main : List Instr)
    (s : σ) (t : τ) (initial : R s t) (post : σ → Predicate) (test : τ → Bool)
    (final : ∀ x y, R x y → (post x).eval env = test y)
    (i : Nat) (rows : Array WordSchedule.Row)
    (compiled : WordSchedule.compile (program c defs main s post) = .ok (i,rows)) :
    (WordSchedule.reconstruct i rows).map (BVLogicalExpr.eval env) =
      some (((execList e (ReleaseControl.invoke e defs) [] 0 t main).map test).getD false) := by
  rw [WordSchedule.compile_correct _ _ _ compiled,program_eq ok defs main s t initial post test final]

end RegScript.NanoBase.Symbolic.Control
