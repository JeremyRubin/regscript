import RegScript.CSource.Dispatch.Switch
import RegScript.Verifier.Parsing

namespace RegScript.CSource.Dispatch
open Clang

/-- Looking up an imported function selects its own tree.
In particular, a failed lookup cannot make a parser rejection pass. -/
theorem read_lookup_iff {x : Imported} (mem : x ∈ Release.imports)
    (tree : Tree) :
    Clang.read tree = lookup x.program.name ↔ tree = x.source := by
  have ok := Release.imports_read x mem
  rw [lookup_import mem]
  exact ⟨fun got => (Clang.sound got).trans (Clang.sound ok).symm,fun eq => eq.symm ▸ ok⟩

end RegScript.CSource.Dispatch
