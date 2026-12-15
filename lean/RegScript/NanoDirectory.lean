import RegScript.NanoArithmetic
import RegScript.NanoUleb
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

def readHeader : Wire → Option (Compute.Header × Wire)
  | [] => none
  | b::tail => do
    let (declared, banks) ← Uleb.decode (UInt8.ofFin b)
    guard (!lt 64 banks)
    if !declared then
      if tail.isEmpty then none else some (⟨banks, none⟩, tail)
    else
      let (amount, rest) ← digits 4 tail
      if lt Compute.blockLimit amount || rest.isEmpty then none else some (⟨banks, some amount⟩, rest)

theorem readHeader_eq : readHeader = Compute.readHeader := by
  funext wire
  cases wire with
  | nil => rfl
  | cons b tail =>
    by_cases banks : b.val % 128 ≤ 64 <;> by_cases short : b.val < 128 <;>
      simp [readHeader, Compute.readHeader, Uleb.decode_eq, digits_eq, guard, failure, banks, short,
        show (128 ≤ b.val) ↔ ¬b.val < 128 by omega,
        show (64 < b.val % 128) ↔ ¬b.val % 128 ≤ 64 by omega]

private def u32 (wire : Wire) : Option (Nat × Wire) :=
  (digits 5 wire).filter fun (n,_) => lt n (2^32)

private theorem u32_eq : u32 = Header.readU32 := by
  funext wire
  simp [u32, Header.readU32, digits_eq]

private def place (used code cap : Nat) : Option Bank := do
  guard (lt 0 code && !lt 1040 code && lt 0 cap)
  let width := if lt 520 code then sub code 520 else code
  let stride := if lt 520 code then add width 2 else width
  guard (!lt 520000 (add used (mul cap stride)))
  return ⟨used, cap, width, stride⟩

private theorem place_eq : place = ReleaseDirectory.place := by
  funext used code cap
  by_cases fixed : code ≤ 520 <;> simp [place, ReleaseDirectory.place, fixed,
    show (520 < code) ↔ ¬code ≤ 520 by omega, and_assoc]

private def banks : Nat → Nat → Wire → Option (List Bank × Nat × Wire)
  | 0, used, wire => some ([], used, wire)
  | count+1, used, wire => do
    let (code, wire) ← u32 wire
    let (cap, wire) ← u32 wire
    let bank ← place used code cap
    let (tail, endOffset, rest) ← banks count (add used (mul cap bank.stride)) wire
    return (bank :: tail, endOffset, rest)

private theorem banks_eq (count used : Nat) (wire : Wire) :
    banks count used wire = bankTable Header.readU32 ReleaseDirectory.place count used wire := by
  induction count generalizing used wire with
  | zero => rfl
  | succ count ih => simp [banks, bankTable, u32_eq, place_eq, ih]

private def sizes : Nat → Wire → Option (List Nat × Wire)
  | 0, wire => some ([], wire)
  | count+1, wire => do
    let (n, wire) ← u32 wire
    guard (lt 0 n)
    let (tail, rest) ← sizes count wire
    return (n :: tail, rest)

private theorem sizes_eq (count : Nat) (wire : Wire) :
    sizes count wire = lengths Header.readU32 count wire := by
  induction count generalizing wire with
  | zero => rfl
  | succ count ih => simp [sizes, lengths, ih, u32_eq]

private def bodies : List Nat → Wire → Option (List Bytes × Bytes)
  | [], wire => some ([], bytes wire)
  | n::rest, wire => do
    guard (!lt wire.length n)
    let (defs, main) ← bodies rest (wire.drop n)
    return (bytes (wire.take n) :: defs, main)

private theorem bodies_eq (ns : List Nat) (wire : Wire) :
    bodies ns wire = splitBodies ns wire := by
  induction ns generalizing wire with
  | nil => rfl
  | cons n ns ih => simp [bodies, splitBodies, ih]

def parse (program : Bytes) : Option (ReleaseDirectory.Directory × Nat) := do
  let (header, wire) ← readHeader (program.map UInt8.toFin)
  let (slots, used, wire) ← banks header.banks 0 wire
  let (count, wire) ← u32 wire
  guard (!lt 255 count)
  let (lengths, wire) ← sizes count wire
  let (defs, main) ← bodies lengths wire
  return (⟨header, slots, used, defs, main⟩, add header.banks count)

theorem parse_eq : parse = ReleaseDirectory.parse := by
  funext bs
  simp [parse, ReleaseDirectory.parse, layout, readHeader_eq, banks_eq, u32_eq, sizes_eq, bodies_eq]

end RegScript.NanoBase.Directory
