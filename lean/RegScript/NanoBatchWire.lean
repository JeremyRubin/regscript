import RegScript.NanoBank
import RegScript.NanoWire
import RegScript.NanoUleb
import RegScript.NanoBatchFrame
import RegScript.NanoBatchPolicy

namespace RegScript.NanoBase.BatchWire
open Arithmetic ReleaseBatch

private def slice (n : Nat) (wire : Bytes) :=
  if lt wire.length n then none else some (wire.take n, wire.drop n)

private theorem slice_eq (n : Nat) (wire : Bytes) : slice n wire =
    (if n ≤ wire.length then some (wire.take n,wire.drop n) else none) := by
  by_cases fits : n ≤ wire.length <;> simp [slice, fits, show (wire.length < n) ↔ ¬n ≤ wire.length by omega]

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
  let (r, rest) ← BatchFrame.read routines bs
  let batch ← do
    guard (BatchPolicy.check r.arities r.banks banks free)
    let schedule ← calls r.arities r.banks.length r.payload.length r.payload
    pure (ReleaseBatch.Batch.mk r.visits r.banks r.arities schedule)
  return (batch,rest)

theorem read_eq (routines banks free : Nat) (bs : Bytes) :
    read routines banks free bs = ReleaseBatch.read routines banks free bs := by
  simp only [read,ReleaseBatch.read,BatchFrame.read_eq]
  congr 1
  funext pair
  obtain ⟨r,rest⟩ := pair
  by_cases size : 4*r.banks.length≤free <;>
    by_cases arities : r.arities.all (fun b => decide (b.toNat≤15)) <;>
    by_cases ids : r.banks.all (fun b => decide (b.toNat<banks)) <;>
    simp [Raw.decode,BatchPolicy.check_eq,size,arities,ids,guard,failure,calls_eq,Option.bind_assoc]

end RegScript.NanoBase.BatchWire
