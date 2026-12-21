import RegScript.CSource.Memory.UlebIR
import RegScript.Header

namespace RegScript.CSource.UlebIR
open RestrictedC (uleb32)

/-- The general Clang parser and the specialized reader identify
exactly the same release declaration among arbitrary input trees. -/
theorem read_iff (t : Tree) :
    Clang.read t = some code ↔ UlebRead.read t = some uleb32 := by
  have found : Clang.read Header.importedUleb = some code :=
    Clang.Helpers.memory_read _ (List.getElem_mem (l := Clang.Helpers.memory) (n := 2) (by decide))
  constructor
  · intro ok
    rw [Clang.sound ok, ← Clang.sound found]
    exact Header.uleb_source
  · intro ok
    rw [UlebRead.sound ok, ← UlebRead.sound Header.uleb_source]
    exact found

theorem generated : Clang.read uleb32.tree = some code :=
  (read_iff _).mpr UlebRead.round_trip

theorem imported : Clang.read Header.importedUleb = some code := by
  rw [UlebRead.sound Header.uleb_source,generated]

end RegScript.CSource.UlebIR
