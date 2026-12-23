import RegScript.ReleaseSlice
import RegScript.ReleaseFieldOps
import RegScript.CSourceReleaseEffects

namespace RegScript.ReleaseMachine
open VM CSource

def sliceOut (fromC : Bool) (v : Bytes) (byteMode : Bool) (start len out : Nat) : Option Bytes := do
  let unit := if byteMode then 8 else 1
  let i := start * unit
  let bits := len * unit
  guard (out > 0 ∧ bits ≤ 8*out ∧ i+bits ≤ 8*v.length)
  return if fromC then CSource.ReleaseFieldOps.slice v byteMode start len out
    else bigEndian (field (unsigned v) (8*v.length) i bits) out

theorem sliceOut_eq (v : Bytes) (bytes : Bool) (start len out : Nat) :
    sliceOut true v bytes start len out = sliceOut false v bytes start len out := by
  let u : Nat := if bytes then 8 else 1
  by_cases good : out > 0 ∧ len*u ≤ 8*out ∧ start*u+len*u ≤ 8*v.length
  · have ok := CSource.ReleaseFieldOps.slice_eq v bytes start len out
      (by simpa only [Nat.add_mul] using good.2.2) good.2.1
    simp only [sliceOut, Bool.false_eq_true, ↓reduceIte, ok]
  · dsimp [u] at good
    simp only [sliceOut, guard, good, ↓reduceIte]
    rfl

end RegScript.ReleaseMachine
