import RegScript.CSource.Dispatch.Resolution
import RegScript.CSource.Dispatch.Switch
import RegScript.Verifier.Parsing

namespace RegScript.CSource.Dispatch
open Clang

/-- Looking up an imported function selects its own tree.
In particular, a failed lookup cannot make a parser rejection pass. -/
theorem read_lookup_iff {x : Imported} (mem : x ∈ Release.imports)
    (tree : Tree) :
    Clang.read tree = lookup x.program.name ↔ tree = x.source :=
  Resolves.iff ⟨x.program,lookup_import mem,Release.imports_read x mem⟩ tree

end RegScript.CSource.Dispatch
