import RegScript.CSource.Clang.Check

namespace RegScript.CSource.Clang

open Lean in
/-- Emit an ordinary theorem per imported function. The final proof
enumerates membership, so a changed row count also fails the check. -/
macro "check_clang_table " xs:ident count:num &" as " name:ident : command => do
  let mut checks := #[]
  let mut rows := #[]
  for i in [:count.getNat] do
    let id := mkIdent (name.getId.appendAfter s!"_{i}")
    let n := Syntax.mkNumLit (toString i)
    checks := checks.push (← `(private theorem $id : $xs[$n].parsed := by check_clang_read))
    rows := rows.push id
  let mut proof ← `(show ∀ x ∈ ([] : List Imported), read x.source = some x.program from by simp)
  for id in rows.reverse do
    proof ← `(List.forall_mem_cons.mpr ⟨$id,$proof⟩)
  let result ← `(theorem $name : ∀ x ∈ $xs, read x.source = some x.program := $proof)
  return ⟨mkNullNode (checks.push result)⟩

/-- Parsing the ordered source list succeeds without losing, duplicating
or reordering a function. Each result is the full imported record. -/
theorem Imported.read_all {xs : List Imported}
    (checked : ∀ x ∈ xs, read x.source = some x.program) :
    (xs.map source).mapM read = some (xs.map program) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨ok,rest⟩ := List.forall_mem_cons.mp checked
    simp only [List.map_cons,List.mapM_cons,ok,ih rest]
    rfl

end RegScript.CSource.Clang
