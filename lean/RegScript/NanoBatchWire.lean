import RegScript.NanoBank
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

private def arg (cursors : Nat) : Bytes → Option (Arg × Bytes)
  | [] => none
  | src::tail => do
    guard (!lt cursors src.toNat)
    let (n, rest) ← Uleb.u32 tail
    if byteEq src 0 then
      guard (!lt 520 n)
      let (bytes, tail) ← slice n rest
      return (.literal bytes, tail)
    return (.fromBank (sub src.toNat 1) n, rest)

private theorem arg_eq (cursors : Nat) (wire : Bytes) :
    arg cursors wire = readArg cursors wire := by
  cases wire with
  | nil => rfl
  | cons b bs => simp [arg,readArg,byteEq_eq,Uleb.u32_eq,slice_eq]; rfl

private def args (cursors : Nat) : Nat → Bytes → Option (List Arg × Bytes)
  | 0, bs => some ([],bs)
  | n+1, bs => do
    let (a, rest) ← arg cursors bs
    let (tail, rest) ← args cursors n rest
    return (a::tail,rest)

private def call (arities : Bytes) (cursors : Nat) (wire : Bytes) : Option (Call × Bytes) := do
  let (id, bs) ← Uleb.u32 wire
  let count ← Bank.indexed arities id
  let (as, rest) ← args cursors count.toNat bs
  return (⟨id,as⟩,rest)

private theorem call_eq (arities : Bytes) (cursors : Nat) (wire : Bytes) :
    call arities cursors wire = record arities cursors wire := by
  simp only [call,record,Uleb.u32_eq,Bank.indexed_eq]
  congr 1
  funext pair
  congr 1
  funext count
  congr 1
  generalize count.toNat = n
  generalize pair.snd = bs
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    rw [args]
    simp only [arg_eq]
    congr 1
    funext pair
    congr 1
    apply ih

private def calls (arities : Bytes) (cursors : Nat) : Nat → Bytes → Option (List Call)
  | _, [] => some []
  | 0, _::_ => none
  | n+1, b::bs => do
    let (c,rest) ← call arities cursors (b::bs)
    return c::(← calls arities cursors n rest)

private theorem calls_eq (arities : Bytes) (cursors n : Nat) (bs : Bytes) :
    calls arities cursors n bs = records arities cursors n bs := by
  induction n generalizing bs with
  | zero => cases bs <;> rfl
  | succ n ih => cases bs <;> simp only [calls,records,call_eq,ih]

def read (routines banks free : Nat) (bs : Bytes) : Option (ReleaseBatch.Batch × Bytes) := do
  let (r, rest) ← raw routines bs
  let batch ← do
    guard (!lt free (r.banks.length <<< 2))
    guard (r.arities.all fun b => !lt 15 b.toNat)
    guard (r.banks.all fun b => lt b.toNat banks)
    let schedule ← calls r.arities r.banks.length r.payload.length r.payload
    pure (ReleaseBatch.Batch.mk r.visits r.banks r.arities schedule)
  return (batch,rest)

theorem read_eq (routines banks free : Nat) (bs : Bytes) :
    read routines banks free bs = ReleaseBatch.read routines banks free bs := by
  simp [read,ReleaseBatch.read,Raw.decode,raw_eq,calls_eq,Nat.shiftLeft_eq,
    show 2^2 = 4 by decide, Nat.mul_comm _ 4, Option.bind_assoc]

end RegScript.NanoBase.BatchWire
