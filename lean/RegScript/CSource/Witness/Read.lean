import RegScript.CSource.Witness.Loop

namespace RegScript.CSource.Witness

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- Retain the surrounding statements for composition with the parameter
guards and control checks. Use the positional binding of both size_t
arguments. -/
structure Prefix where
  guards : List Tree
  body : List Statement
  rest : List Tree

def extract : Tree → Option Prefix
  | .node "FunctionDecl static verify_input:_Bool (RsWorkspace *, const RsVerifier *, const RsSpan *, size_t, size_t, const uint32_t *, RsResult *)"
      [.node "ParmVarDecl w:RsWorkspace *" [], .node "ParmVarDecl v:const RsVerifier *" [],
       .node "ParmVarDecl items:const RsSpan *" [], .node "ParmVarDecl count:size_t" [],
       .node "ParmVarDecl physical_program_bytes:size_t" [],
       .node "ParmVarDecl remaining_ticks:const uint32_t *" [], .node "ParmVarDecl result:RsResult *" [],
       .node "CompoundStmt" (a :: b :: c ::
         .node "DeclStmt" [.node "VarDecl physical:size_t" [.node "ImplicitCastExpr IntegralCast:size_t"
           [.node "IntegerLiteral 1:int" []]]] :: forStmt :: rest)] => do
    return ⟨[a,b,c], ← decode forStmt, rest⟩
  | _ => none

theorem decoded : (extract source).isSome = true := by rfl

def program := (extract source).get decoded

def itemBytes (n : Nat) := n + if n < 253 then 1 else if n ≤ 65535 then 3 else 5

def used (i : Nat) (span : Span) (transmitted : Option Nat) :=
  if i = 1 then transmitted.getD span.length else span.length

private def compiled (s : State) : Option Nat :=
  let n := s.span.length
  if n > maxWitness ∨ (n ≠ 0 ∧ s.span.present = false) then none else
  let v := used s.index s.span s.transmitted
  if v > maxWitness then none else
  let sum := (s.physical + itemBytes v % 2^64) % 2^64
  if sum > maxWitness then none else some sum

private def truth (n : Nat) := n != 0

private def rejectIf (p : State → Bool) : Statement :=
  fun s => if truth (p s).toNat then none else some s

private def invalid (s : State) : Bool :=
  truth (decide (s.n > maxWitness)).toNat ||
    truth (truth s.n && truth (!truth s.span.present.toNat).toNat).toNat

private def overrideLength : Statement :=
  fun s => some (if truth (truth (s.index == 1).toNat && truth s.transmitted.isSome.toNat).toNat
    then {s with n := s.transmitted.getD 0} else s)

private def charge : Statement := fun s =>
  let bytes := if truth (decide (s.n < 253)).toNat then 1 else
    if truth (decide (s.n ≤ 65535)).toNat then 3 else 5
  some {s with physical := (s.physical + (s.n + bytes) % 2^64) % 2^64}

private theorem steps : program.body =
    [rejectIf invalid, overrideLength, rejectIf (fun s => decide (s.n > maxWitness)),
     charge, rejectIf (fun s => decide (s.physical > maxWitness))] := by rfl

private theorem truth_bool (b : Bool) : truth b.toNat = b := by cases b <;> rfl

private theorem apply_override (s : State) :
    overrideLength {s with n := s.span.length} =
      some {s with n := used s.index s.span s.transmitted} := by
  simp only [overrideLength, truth_bool, used]
  cases s.transmitted <;> by_cases h : s.index = 1 <;> simp [h]

private theorem execute (s : State) : iteration program.body s = compiled s := by
  rw [iteration, steps]
  simp only [List.foldlM_cons, rejectIf, invalid, truth_bool, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  have nz (n : Nat) : truth n = true ↔ n ≠ 0 := by simp [truth]
  simp only [nz, compiled, gt_iff_lt]
  split
  · rfl
  simp only [bind, Option.bind_some, apply_override]
  split
  · rfl
  simp only [charge, truth_bool, decide_eq_true_eq, Option.bind_some, List.foldlM_nil, pure, itemBytes]
  repeat' split
  all_goals rfl

/-- Both size_t additions fit before truncation. The transmitted size
can replace only the already checked decoded program length. -/
theorem iteration_eq (s : State) (bounded : s.physical ≤ maxWitness) :
    iteration program.body s =
      let v := used s.index s.span s.transmitted
      let next := s.physical + itemBytes v
      if s.span.length ≤ maxWitness ∧ (s.span.length = 0 ∨ s.span.present = true) ∧
          next ≤ maxWitness then some next else none := by
  rw [execute, compiled]
  have cap : maxWitness = 4000000 := rfl
  dsimp only
  generalize used s.index s.span s.transmitted = v
  have lower : v ≤ itemBytes v := by unfold itemBytes; omega
  have upper : itemBytes v ≤ v+5 := by unfold itemBytes; split <;> first | omega | split <;> omega
  by_cases over : maxWitness < v
  · rw [if_neg (by omega : ¬(s.span.length ≤ maxWitness ∧ (s.span.length = 0 ∨ s.span.present = true) ∧ s.physical + itemBytes v ≤ maxWitness))]
    rw [if_pos over]
    split <;> rfl
  rw [if_neg over, Nat.mod_eq_of_lt (by omega : itemBytes v < 2^64),
    Nat.mod_eq_of_lt (by omega : s.physical + itemBytes v < 2^64)]
  cases s.span.present <;> simp
  all_goals repeat' split
  all_goals first | rfl | omega

end RegScript.CSource.Witness
