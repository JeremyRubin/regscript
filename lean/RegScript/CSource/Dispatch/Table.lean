import RegScript.Verifier.Imports

namespace RegScript.CSource.Dispatch
open RestrictedC.Verifier Clang

set_option maxRecDepth 16384

def lookup (name : String) : Option Program :=
  (Release.imports.map Imported.program).find? (·.name == name)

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

end RegScript.CSource.Dispatch
