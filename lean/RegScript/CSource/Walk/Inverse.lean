import RegScript.CSource.Walk.Sequencing
import RegScript.CSource.Walk.Step

namespace RegScript.CSource.Walk
open Step (Action Test Code)
open RestrictedC.Verifier (stmts stmts_append)
open RestrictedC.Verifier.Walk (lowerStep stepHandler)

set_option maxRecDepth 8192

private def trees (code : Code) := stmts .ullong false (lowerStep code)
private def actionTree (a : Action) := (RestrictedC.Verifier.Walk.stepAction a).tree .ullong false
private def testTree (t : Test) := (RestrictedC.Verifier.Walk.stepTest t).tree .ullong

private theorem test_ok (t : Test) : stepTest (testTree t) = some t := by cases t <;> rfl

private theorem act_ok (a : Action) :
    statement (actionTree a) = some (.act a) := by cases a <;> rfl

private theorem single_ok (t : Test) (a : Action) :
    statement (.node "IfStmt" [testTree t,actionTree a]) = some (.single t a) := by
  cases a <;>
    change (do return Code.single (← stepTest (testTree t)) (← stepAction _)) = _ <;>
    rw [test_ok] <;> rfl

private def Suffix (xs : List Tree) : Option Code → Prop
  | none => xs = []
  | some p => statements xs = some p

private theorem cons_ok {node : Tree} {p : Code} {xs : List Tree} {tail : Option Code}
    (head : statement node = some p) (rest : Suffix xs tail) :
    statements (node :: xs) = some (p.prepend tail) := by
  cases tail with
  | none =>
    obtain rfl : xs = [] := rest
    simp [statements, head, Code.prepend]
  | some y =>
    change statements xs = some y at rest
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [statements, head]
      simp [rest, Code.prepend]

/-- Appending a parsed suffix only extends the outermost statement
list. Each nested block starts with an empty continuation. -/
private theorem read_append (p : Code) (xs : List Tree) (rest : Option Code)
    (ok : Suffix xs rest) :
    statements (trees p ++ xs) = some (p.flatten rest) := by
  induction p generalizing xs rest with
  | seq x y ihx ihy =>
    have eq : trees (.seq x y) = trees x ++ trees y := stmts_append _ _ _ _
    rw [eq, List.append_assoc]
    exact ihx _ (some (y.flatten rest)) (ihy xs rest ok)
  | act a =>
    have eq : trees (.act a) = [actionTree a] := by cases a <;> rfl
    rw [eq]
    exact cons_ok (act_ok a) ok
  | single t a =>
    have eq : trees (.single t a) = [.node "IfStmt" [testTree t,actionTree a]] := by
      cases t <;> rfl
    rw [eq]
    exact cons_ok (single_ok t a) ok
  | branch t x ih =>
    have read : statements (trees x) = some (x.flatten none) := by
      simpa using ih [] none rfl
    have head : statement (.node "IfStmt" [testTree t,.node "CompoundStmt" (trees x)]) =
        some (.branch t (x.flatten none)) := by
      simp [statement, test_ok, read]
    exact cons_ok head ok
  | elseIf t x u y ihx ihy =>
    have first : statements (trees x) = some (x.flatten none) := by
      simpa using ihx [] none rfl
    have second : statements (trees y) = some (y.flatten none) := by
      simpa using ihy [] none rfl
    have head : statement (.node "IfStmt" [testTree t,.node "CompoundStmt" (trees x),
        .node "IfStmt" [testTree u,.node "CompoundStmt" (trees y)]]) =
        some (.elseIf t (x.flatten none) u (y.flatten none)) := by
      simp [statement, test_ok, first, second]
    exact cons_ok head ok

theorem step_iff (tree : Tree) (p : Code) :
    decodeStep tree = some (p.flatten none) ↔ tree = (stepHandler p).tree false := by
  apply decodeHandler.unique
  have emitted : stepHandler (p.flatten none) = stepHandler p := by
    simp [stepHandler, Code.lower_flatten]
  apply Option.filter_eq_some_iff.mpr
  constructor
  · dsimp +instances only [stepHandler, RestrictedC.Verifier.Program.tree]
    change statements (trees p) = some _
    simpa using read_append p [] none rfl
  · rw [emitted]
    exact (Tree.same_iff _ _).mpr rfl

end RegScript.CSource.Walk
