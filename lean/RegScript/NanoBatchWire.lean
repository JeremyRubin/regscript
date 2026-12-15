import RegScript.NanoWire
import RegScript.NanoUleb

namespace RegScript.NanoBase.BatchWire
open Arithmetic ReleaseBatch

private def slice (n : Nat) (wire : Bytes) :=
  if lt wire.length n then none else some (wire.take n, wire.drop n)

private theorem slice_eq (n : Nat) (wire : Bytes) : slice n wire =
    (if n ≤ wire.length then some (wire.take n,wire.drop n) else none) := by
  by_cases fits : n ≤ wire.length <;> simp [slice, fits, show (wire.length < n) ↔ ¬n ≤ wire.length by omega]

private def raw (routines : Nat) : Bytes → Option (Raw × Bytes)
  | [] => none
  | last::wire => do
    let (size, wire) ← Uleb.u32 wire
    guard (lt 0 size)
    let (arities, wire) ← slice routines wire
    let (cursors, wire) ← Uleb.u32 wire
    guard (!lt 255 cursors)
    let (ids, wire) ← slice cursors wire
    let (payload, rest) ← slice size wire
    return (⟨add last.toNat 1, arities, ids, payload⟩, rest)

private theorem raw_eq (routines : Nat) (wire : Bytes) :
    raw routines wire = readRaw routines wire := by
  cases wire with
  | nil => rfl
  | cons b bs =>
    simp [raw,readRaw,Uleb.u32_eq,slice_eq]
    rfl

def read (routines banks free : Nat) (bs : Bytes) : Option (ReleaseBatch.Batch × Bytes) := do
  let (r, rest) ← raw routines bs
  let batch ← do
    guard (!lt free (r.banks.length <<< 2))
    guard (r.arities.all fun b => !lt 15 b.toNat)
    guard (r.banks.all fun b => lt b.toNat banks)
    let schedule ← records r.arities r.banks.length r.payload.length r.payload Uleb.u32
    pure (ReleaseBatch.Batch.mk r.visits r.banks r.arities schedule)
  return (batch,rest)

theorem read_eq (routines banks free : Nat) (bs : Bytes) :
    read routines banks free bs = ReleaseBatch.read routines banks free bs := by
  simp [read,ReleaseBatch.read,Raw.decode,raw_eq,Uleb.u32_eq,Nat.shiftLeft_eq,
    show 2^2 = 4 by decide, Nat.mul_comm _ 4, Option.bind_assoc]

end RegScript.NanoBase.BatchWire
