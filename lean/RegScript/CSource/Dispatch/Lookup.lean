import RegScript.CSource.Dispatch.Switch
import RegScript.Verifier.Parsing

namespace RegScript.CSource.Dispatch
open Clang

set_option maxRecDepth 16384

/-- Dispatch searches all imported handlers together, including the
static helpers that C would normally resolve per translation unit. -/
theorem unique_names : (Release.imports.map (·.program.name)).Nodup := by
  decide +kernel

private theorem find_name {x : Imported} {xs : List Imported}
    (unique : (xs.map (·.program.name)).Nodup) (mem : x ∈ xs) :
    (xs.map Imported.program).find? (·.name == x.program.name) = some x.program := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl | mem
    · simp
    have ne : y.program.name ≠ x.program.name :=
      fun eq => absent (List.mem_map.mpr ⟨x,mem,eq.symm⟩)
    simp [ne,ih rest mem]

theorem lookup_import {x : Imported} (mem : x ∈ Release.imports) :
    lookup x.program.name = some x.program :=
  find_name unique_names mem

/-- Looking up an imported function selects its own tree.
In particular, a failed lookup cannot make a parser rejection pass. -/
theorem read_lookup_iff {x : Imported} (mem : x ∈ Release.imports)
    (tree : Tree) :
    Clang.read tree = lookup x.program.name ↔ tree = x.source := by
  have ok := Release.imports_read x mem
  rw [lookup_import mem]
  exact ⟨fun got => (Clang.sound got).trans (Clang.sound ok).symm,fun eq => eq.symm ▸ ok⟩

end RegScript.CSource.Dispatch
