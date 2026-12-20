import RegScript.CSource.Clang.Table
import RegScript.Zstd.Recovery

namespace RegScript.Zstd.Recovery
open CSource CSource.Clang RestrictedC

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- Strip the final attribute only when the imported record calls
for one. The unannotated tree must still reproduce the program. -/
private def bare (x : Imported) : Imported where
  source := if x.alwaysInline then (splitAttribute x.source).2 else x.source
  program := x.program
  alwaysInline := false
  projected := by
    rw [x.projected]
    cases x.alwaysInline with
    | false => rfl
    | true =>
      change (splitAttribute (let .node tag xs := x.program.tree false
        Tree.node tag (xs ++ [.node "AlwaysInlineAttr" []]))).2 = x.program.tree false
      generalize x.program.tree false = tree
      cases tree
      simp [splitAttribute]

private def bodies := (imports ++ portable).map bare

check_clang_table bodies 32 as bodies_read

def record (x : Imported) := (x.alwaysInline,x.program)

/-- The kernel checks the same attribute split that the importer
performed before parsing. This includes both floor_log2 versions. -/
theorem read_imports :
    ∀ x ∈ imports ++ portable, readDeclaration x.source = some (record x) := by
  have shape : (imports ++ portable).map (fun x => splitAttribute x.source) =
      (imports ++ portable).map (fun x => (x.alwaysInline,(bare x).source)) := by rfl
  intro x mem
  have attr := List.map_inj_left.mp shape x mem
  have parsed := bodies_read (bare x) (List.mem_map_of_mem mem)
  rw [readDeclaration,attr]
  simp only [parsed]
  rfl

private theorem parse_all {xs : List Imported}
    (checked : ∀ x ∈ xs, readDeclaration x.source = some (record x)) :
    (xs.map Imported.source).mapM readDeclaration = some (xs.map record) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨ok,rest⟩ := List.forall_mem_cons.mp checked
    simp only [List.map_cons,List.mapM_cons,ok,ih rest]
    rfl

theorem round_trip :
    (expected layout.val).mapM readDeclaration = some (imports.map record) := by
  rw [← layout.property]
  exact parse_all (List.forall_mem_append.mp read_imports).1

theorem portable_round_trip :
    [Native.highBitTree portableLog2].mapM readDeclaration = some (portable.map record) := by
  rw [← portable_recovered,← Imported.trees]
  exact parse_all (List.forall_mem_append.mp read_imports).2

open Lean in
run_cmd do
  for name in [``Clang.readDeclaration_sound,``read_imports,``round_trip,``portable_round_trip] do
    for ax in ← collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in decoder parser proof {name}"

end RegScript.Zstd.Recovery
