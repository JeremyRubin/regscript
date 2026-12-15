import RegScript.Transaction
import RegScript.Compute
import RegScript.Hash

/-! Raw 0xda witness authentication. A compressed presentation has different
physical bytes and requires a 4h transport decoder before leaf authentication. -/
namespace RegScript.ReleaseHost
open Host

structure Envelope where
  stream : Bytes
  leaf : Bytes
  annex : Option Bytes
  physical : Nat
  declared : Option Nat

def authenticate (spent : Output) (witness : List Bytes) : Option Envelope := do
  let physical := witnessSize witness
  guard (physical ≤ Compute.blockLimit)
  let last :: tail := witness.reverse | none
  let (items, annex) := if last.head? == some 0x50 then (tail, some last)
    else (last :: tail, none)
  let [control, program, stream] := items | none
  let 0xdb :: path := control | none
  guard (path.length % 32 == 0 && path.length ≤ 4096)
  let leaf := tagged Hash.sha256 "TapLeaf" (0xda :: varBytes program)
  guard (spent.script == [0x52, 0x20] ++ merkleRoot Hash.sha256 path leaf)
  let (header, _) ← Compute.readHeader (program.map UInt8.toFin)
  return ⟨stream, leaf, annex, physical, header.declared⟩

end RegScript.ReleaseHost
