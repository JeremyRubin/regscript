import RegScript.CSource.Dispatch.Lookup

namespace RegScript.CSource.Dispatch
open RestrictedC.Verifier Clang

variable {p : Program} (mem : p ∈ Release.generators)
include mem

private theorem imported :
    ∃ item ∈ Release.imports, item.program = Canonical.program Release.layout.val p := by
  have present := List.mem_map_of_mem (f := Canonical.program Release.layout.val) mem
  rw [← Release.recovered.1] at present
  exact List.mem_map.mp present

private theorem normalized :
    (Canonical.program Release.layout.val p).tree false = p.tree false Release.layout.val := by
  have same := Release.normalize_preserves_trees Release.layout.val
  rw [List.map_map] at same
  exact List.map_inj_left.mp same p mem

/-- Select by name, independently of the generator's position in
the release. Every such lookup succeeds with its normalized body. -/
theorem lookup_generator :
    lookup p.name = some (Canonical.program Release.layout.val p) := by
  obtain ⟨item,here,record⟩ := imported mem
  have found := lookup_import here
  rw [record] at found
  exact found

/-- An arbitrary typed tree selects this function exactly when it
agrees with the original generator, before ABI normalization. -/
theorem generator_iff (tree : Tree) :
    Clang.read tree = lookup p.name ↔ tree = p.tree false Release.layout.val := by
  obtain ⟨item,here,record⟩ := imported mem
  have source := Clang.sound (Release.imports_read item here)
  rw [record, normalized mem] at source
  have named : p.name = item.program.name := by rw [record]; rfl
  rw [named, read_lookup_iff here, source]

/-- Get executable input from the imported program selected by name.
The generator supplies the symbol and a proof that lookup succeeds. -/
def selectedTree (p : Program) (present : p ∈ Release.generators) :
    { t : Tree // Clang.read t = lookup p.name } := by
  have found := lookup_generator present
  refine ⟨((lookup p.name).get (Option.isSome_of_eq_some found)).tree false,?_⟩
  apply (generator_iff present _).mpr
  rw [Option.get_of_eq_some _ found,normalized present]

end RegScript.CSource.Dispatch
