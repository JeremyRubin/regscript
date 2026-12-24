import RegScript.Nano.Arithmetic
import RegScript.Nano.Directory.Bank
import RegScript.Nano.Encoding.Uleb
import RegScript.ReleaseDirectory

namespace RegScript.NanoBase.Directory

open Arithmetic ReleaseDirectory

private def digits : Nat → Wire → Option (Nat × Wire)
  | 0, _ | _, [] => none
  | fuel+1, b::tail => do
    let (more, low) ← Uleb.decode (UInt8.ofFin b)
    if !more then return (low, tail)
    let (high, rest) ← digits fuel tail
    guard (lt 0 high)
    return (add low (high <<< 7), rest)

private theorem digits_eq (fuel : Nat) (wire : Wire) :
    digits fuel wire = Compute.readUleb fuel wire := by
  induction fuel generalizing wire with
  | zero => rfl
  | succ fuel ih =>
    cases wire with
    | nil => rfl
    | cons b tail =>
      have bound := b.isLt
      by_cases small : b.val < 128
      · simp [digits, Compute.readUleb, Uleb.decode_eq, small, Nat.mod_eq_of_lt small,
          Nat.not_le_of_gt small]
      · simp [digits, Compute.readUleb, Uleb.decode_eq, small, Nat.le_of_not_gt small, ih,
          show b.val % 128 = b.val - 128 by omega, Nat.shiftLeft_eq, Nat.mul_comm]
        cases rec : Compute.readUleb fuel tail with
        | none => rfl
        | some pair => obtain ⟨n,rest⟩ := pair; cases n <;> rfl

private def counts (h : Nat) (amount : Option Nat) (tail : Wire) :
    Option (Compute.Header × Wire) := do
  if lt h 63 then
    let (routines, regions) := divMod h 8
    return (⟨regions, routines, amount⟩, tail)
  let n :: rest := tail | none
  let regions := sub h 63
  guard (!lt regions 8 || !lt n.val 8 || (regions == 7 && n.val == 7))
  return (⟨regions, n.val, amount⟩, rest)

private theorem counts_eq : counts = Compute.readCounts := by
  funext h amount tail
  cases tail <;> simp [counts, Compute.readCounts, divMod_eq, guard, failure, or_assoc]

def readHeader : Wire → Option (Compute.Header × Wire)
  | [] => none
  | b::tail => do
    let (declared, h) ← Uleb.decode (UInt8.ofFin b)
    if !declared then counts h none tail
    else
      let (amount, rest) ← digits 4 tail
      if lt Compute.blockLimit amount then none else counts h (some amount) rest

theorem readHeader_eq : readHeader = Compute.readHeader := by
  funext wire
  cases wire with
  | nil => rfl
  | cons b tail =>
    simp [readHeader, Compute.readHeader, Uleb.decode_eq, digits_eq, counts_eq]

private def u32 (wire : Wire) : Option (Nat × Wire) :=
  (digits 5 wire).filter fun (n,_) => lt n (2^32)

private theorem u32_eq : u32 = Header.readU32 := by
  funext wire
  simp [u32, Header.readU32, digits_eq]

private def banks : Nat → Nat → Wire → Option (List Bank × Nat × Wire)
  | 0, used, wire => some ([], used, wire)
  | count+1, used, wire => do
    let (code, wire) ← u32 wire
    let (cap, wire) ← u32 wire
    let bank ← DirectoryBank.place used code cap
    let (tail, endOffset, rest) ← banks count (add used (mul cap bank.stride)) wire
    return (bank :: tail, endOffset, rest)

private theorem banks_eq (count used : Nat) (wire : Wire) :
    banks count used wire = bankTable Header.readU32 ReleaseDirectory.place count used wire := by
  induction count generalizing used wire with
  | zero => rfl
  | succ count ih => simp [banks, bankTable, u32_eq, DirectoryBank.place_eq, ih]

private def sizes : Nat → Wire → Option (List Descriptor × Wire)
  | 0, wire => some ([], wire)
  | count+1, wire => do
    let (n, wire) ← descriptor u32 octet wire
    let (tail, rest) ← sizes count wire
    return (n :: tail, rest)

private theorem sizes_eq (count : Nat) (wire : Wire) :
    sizes count wire = lengths (descriptor Header.readU32 octet) count wire := by
  induction count generalizing wire with
  | zero => rfl
  | succ count ih => simp [sizes, lengths, ih, u32_eq]

private def bodies (ns : List Nat) (wire : Wire) (prev : Option Bytes := none) : Option (List Bytes × Bytes) :=
  match ns with
  | [] => some ([], bytes wire)
  | n::rest => do
    guard (!lt wire.length n)
    let body ← inheritBody n prev (bytes (wire.take n))
    let (defs, main) ← bodies rest (wire.drop n) (some body)
    return (body :: defs, main)

private theorem bodies_eq (ns : List Nat) (wire : Wire) (prev : Option Bytes) :
    bodies ns wire prev = splitBodies ns wire prev := by
  induction ns generalizing wire prev with
  | nil => rfl
  | cons n ns ih => simp [bodies, splitBodies, ih]

def parse (program : Bytes) : Option (ReleaseDirectory.Directory × Nat) := do
  let (header, wire) ← readHeader (program.map UInt8.toFin)
  let (slots, used, wire) ← banks header.banks 0 wire
  guard (!lt 255 (slots.map Bank.cursorCount).sum)
  let (entries, wire) ← sizes header.routines wire
  let lengths := entries.map Descriptor.size
  let (defs, main) ← bodies lengths wire
  return (⟨header, slots, used, defs, main, positions (program.length-wire.length) lengths,
    entries.map Descriptor.arity, entries.map Descriptor.returns⟩, add header.banks header.routines)

theorem parse_eq : parse = ReleaseDirectory.parse := by
  funext bs
  simp [parse, ReleaseDirectory.parse, layout, readHeader_eq, banks_eq, sizes_eq, bodies_eq]

end RegScript.NanoBase.Directory
