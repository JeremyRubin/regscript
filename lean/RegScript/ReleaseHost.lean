import RegScript.Transaction
import RegScript.Compute
import RegScript.FourHWire
import RegScript.Hash

/-! Raw-first 0xda witness authentication with the tagged 4h transport. The
contribution uses the serialized physical witness in either presentation. -/
namespace RegScript.ReleaseHost
open Host

structure Envelope where
  program : Bytes
  stream : Bytes
  leaf : Bytes
  annex : Option Bytes
  physical : Nat
  declared : Option Nat

/-- Try the exact physical item first, including an item starting with 0x04.
A decoded candidate must authenticate independently against the same path. -/
def resolve (commitment : Bytes → Bool) (item : Bytes) (physical : Nat) : Option Bytes := do
  guard (item.length ≤ physical ∧ physical ≤ Compute.blockLimit)
  if commitment item then return item
  let program ← FourHWire.decode ⟨item.toArray⟩ physical
  guard (commitment program)
  return program

theorem resolve_committed {commitment : Bytes → Bool} {item program : Bytes} {physical : Nat}
    (ok : resolve commitment item physical = some program) : commitment program = true := by
  by_cases bound : item.length ≤ physical ∧ physical ≤ Compute.blockLimit
  · by_cases raw : commitment item = true
    · have same : item = program := by simpa [resolve, guard, bound, raw] using ok
      simpa [← same] using raw
    · cases decoded : FourHWire.decode ⟨item.toArray⟩ physical with
      | none => simp [resolve, guard, bound, raw, decoded] at ok
      | some candidate =>
        by_cases valid : commitment candidate = true
        · have same : candidate = program := by simpa [resolve, guard, bound, raw, decoded, valid] using ok
          simpa [← same] using valid
        · simp [resolve, guard, failure, bound, raw, decoded, valid] at ok
  · simp [resolve, guard, failure, bound] at ok

def authenticate (spent : Output) (witness : List Bytes) : Option Envelope := do
  let physical := witnessSize witness
  let last :: tail := witness.reverse | none
  let (items, annex) := if last.head? == some 0x50 then (tail, some last)
    else (last :: tail, none)
  let [control, item, stream] := items | none
  let 0xdb :: path := control | none
  guard (path.length % 32 == 0 && path.length ≤ 4096)
  let tapLeaf (p : Bytes) := tagged Hash.sha256 "TapLeaf" (0xda :: varBytes p)
  let program ← resolve (fun p => spent.script == [0x52, 0x20] ++
    merkleRoot Hash.sha256 path (tapLeaf p)) item physical
  let leaf := tapLeaf program
  let (header, _) ← Compute.readHeader (program.map UInt8.toFin)
  return ⟨program, stream, leaf, annex, physical, header.declared⟩

end RegScript.ReleaseHost
