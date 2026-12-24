import RegScript.Verifier.Parsing
import RegScript.Verifier.Reduction
import RegScript.Zstd.Parser

namespace RegScript.CSource.Clang.Release

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

/-- Verifier declarations have no trailing always-inline attribute.
Check the split on every input to the importer, including helpers. -/
theorem verifier_declarations :
    ∀ x ∈ imports ++ Helpers.imports ++ Reduction.imports, readDeclaration x.source = some (false,x.program) := by
  let xs := imports ++ Helpers.imports ++ Reduction.imports
  have shape : xs.map (fun x => splitAttribute x.source) =
      xs.map (fun x => (false,x.source)) := by rfl
  intro x mem
  rw [readDeclaration,List.map_inj_left.mp shape x mem]
  have checks : ∀ z ∈ xs, read z.source = some z.program :=
    List.forall_mem_append.mpr ⟨verifier_read,Reduction.imports_read⟩
  simp only [checks x mem]
  rfl

def allImports :=
  (imports ++ Helpers.imports ++ Reduction.imports) ++ (Zstd.Recovery.imports ++ Zstd.Recovery.portable)

/-- Run the exact declaration reader used by cPrograms! on the full
release inventory and on the decoder's alternative portable helper. -/
theorem declarations :
    ∀ x ∈ allImports, readDeclaration x.source = some (x.alwaysInline,x.program) := by
  refine List.forall_mem_append.mpr ⟨?_,Zstd.Recovery.read_imports⟩
  intro x mem
  have plain : (imports ++ Helpers.imports ++ Reduction.imports).all (fun x => !x.alwaysInline) := by rfl
  have off := List.all_eq_true.mp plain x mem
  simp only [Bool.not_eq_true'] at off
  rw [off]
  exact verifier_declarations x mem

/-- Unsuccessful reads have no output record. On success the complete
sequence of records determines every input tree in order. -/
private theorem exact_inputs {xs : List Imported}
    (checked : ∀ x ∈ xs, readDeclaration x.source = some (x.alwaysInline,x.program))
    (trees : List Tree) :
    trees.mapM readDeclaration = some (xs.map fun x => (x.alwaysInline,x.program)) ↔
      trees = xs.map Imported.source := by
  induction xs generalizing trees with
  | nil =>
    cases trees <;> simp [bind,pure,Option.bind_eq_some_iff]
  | cons x xs ih =>
    obtain ⟨ok,rest⟩ := List.forall_mem_cons.mp checked
    have one (t : Tree) : readDeclaration t = some (x.alwaysInline,x.program) ↔ t = x.source :=
      ⟨fun got => (readDeclaration_sound got).trans x.projected.symm,fun eq => eq.symm ▸ ok⟩
    cases trees with
    | nil => simp
    | cons t ts =>
      simp [bind,pure,Option.bind_eq_some_iff,one,ih rest]

/-- This includes the portable alternative after the production bodies. -/
theorem declarations_iff (trees : List Tree) :
    trees.mapM readDeclaration = some (allImports.map fun x => (x.alwaysInline,x.program)) ↔
      trees = allImports.map Imported.source :=
  exact_inputs declarations trees

open Lean in
run_cmd do
  for name in [``declarations,``declarations_iff] do
    for ax in ← collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in release parser proof {name}"

end RegScript.CSource.Clang.Release
