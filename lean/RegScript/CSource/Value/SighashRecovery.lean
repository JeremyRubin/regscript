import RegScript.CSource.Value.Sighash
import RegScript.CSource.Dispatch.Switch

namespace RegScript.CSource.Sighash
open RestrictedC.Verifier Clang

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- Run the general parser in the kernel. The expected record comes
from the opcode reader, normalized under the shared release ABI. -/
theorem restored : Clang.read Value.importedSighash =
    some (Canonical.program Release.layout.val program.handler) := by
  rw [emitted,Value.sighash_source]
  cases Release.layout.val <;> apply Clang.recover <;> rfl

theorem release_lookup : Dispatch.lookup "sighash" =
    some (Canonical.program Release.layout.val program.handler) := by
  rw [emitted,Dispatch.lookup_eq]
  rfl

/-- The two readers recognize the very same release handler. This
also rules out another tree passing just one of these two tests. -/
theorem release_iff (tree : Tree) :
    decode tree = some program ↔ Clang.read tree = Dispatch.lookup "sighash" := by
  have ok : decode Value.importedSighash = some program := (Option.some_get decoded).symm
  rw [decode_unique ok,release_lookup]
  constructor
  · rintro rfl
    exact restored
  · intro got
    exact (Clang.sound got).trans (Clang.sound restored).symm

end RegScript.CSource.Sighash
