import RegScript.Zstd.Parser

/-! The typed little-endian readers return unsigned 32-bit words.
Subscripts and pointer arithmetic use byte offsets into a backed span. -/
namespace RegScript.Zstd.Prefix.Little
open RestrictedC.Verifier (Expr Program)
open WordEncoding (Byte)

private abbrev Reader := List Byte → Option UInt32

private def address (p : List Byte) : Expr → Option (List Byte)
  | .load (.param "p" "const uint8_t *") => some p
  | .op "+" "const uint8_t *" x (.num n "int") => do
    let bytes ← address p x
    guard (n ≤ bytes.length)
    return bytes.drop n
  | _ => none

private def word (half : Reader) (p : List Byte) : Expr → Option UInt32
  | .convert .integral "uint32_t" x | .cast .integral "uint32_t" x => do
    let .convert .unqual "uint8_t" (.index "const uint8_t" base (.num n "int")) := x | none
    let bytes ← address p base
    return (← bytes[n]?).toNat.toUInt32
  | .op "<<" "uint32_t" x (.num n "int") => do
    guard (n < 32)
    return (← word half p x) <<< n.toUInt32
  | .op "|" "uint32_t" x y => return (← word half p x) ||| (← word half p y)
  | .call "uint32_t" (.convert .function "uint32_t (*)(const uint8_t *)"
      (.fn "le16" "uint32_t (const uint8_t *)")) [base] => do
    half (← address p base)
  | _ => none

private def run (name : String) (half : Reader) : Program → Reader
  | ⟨fn,"uint32_t","static ",[⟨"p","const uint8_t *",none,none,false⟩],.block [.ret x]⟩ =>
    fun p => do
      guard (fn = name)
      word half p x
  | _ => fun _ => none

def invoke (short long : Program) (name : String) (p : Option (List Byte)) : Option Nat := do
  let bytes ← p
  let half := run "le16" (fun _ => none) short
  let value ← match name with
    | "le16" => half bytes
    | "le32" => run "le32" half long bytes
    | _ => none
  return value.toNat

def short :=
  (Recovery.imports.find? (fun x => x.program.name == "le16")).get (by rfl)

def long :=
  (Recovery.imports.find? (fun x => x.program.name == "le32")).get (by rfl)

def call := invoke short.program long.program

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private def pair (a b : Byte) := a.toNat.toUInt32 ||| (b.toNat.toUInt32 <<< 8)

private theorem pair_eq (a b : Byte) :
    (pair a b).toNat = Native.le16 a.toNat b.toNat := by
  have lo := a.isLt
  have hi := b.isLt
  have ca : a.toNat.toUInt32.toNat = a.toNat :=
    UInt32.toNat_ofNat_of_lt' (by change _ < 2^32; omega)
  have cb : b.toNat.toUInt32.toNat = b.toNat :=
    UInt32.toNat_ofNat_of_lt' (by change _ < 2^32; omega)
  rw [pair,UInt32.toNat_or,UInt32.toNat_shiftLeft,ca,cb]
  change a.toNat ||| ((b.toNat <<< 8) % 2^32) = _
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : b.toNat <<< 8 < 2^32)]
  rfl

theorem le16 (a b : Byte) (rest : List Byte) :
    call "le16" (some (a :: b :: rest)) = some (Native.le16 a.toNat b.toNat) := by
  change some (pair a b).toNat = _
  rw [pair_eq]

theorem le32 (a b c d : Byte) (rest : List Byte) :
    call "le32" (some (a :: b :: c :: d :: rest)) =
      some (Native.le32 a.toNat b.toNat c.toNat d.toNat) := by
  change some (pair a b ||| (pair c d <<< 16)).toNat = _
  rw [UInt32.toNat_or,UInt32.toNat_shiftLeft,pair_eq,pair_eq]
  have small := Native.le16_lt c.isLt d.isLt
  change some (Native.le16 a.toNat b.toNat ||| ((Native.le16 c.toNat d.toNat <<< 16) % 2^32)) = _
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega :
    Native.le16 c.toNat d.toNat <<< 16 < 2^32)]
  rfl

open CSource.Clang (readDeclaration)
open RestrictedC (le16Program le32Program)

/-- Both nested and direct calls use the functions parsed from the
same translation unit as the prefix reader. -/
theorem parsed (name : String) (p : Option (List Byte)) :
    (do
      let (false,half) ← readDeclaration (le16Program.tree "le16") | none
      let (false,full) ← readDeclaration (le32Program.tree "le32") | none
      invoke half full name p) = call name p := by
  have shortMem : short ∈ Recovery.imports := List.get_find?_mem _
  have longMem : long ∈ Recovery.imports := List.get_find?_mem _
  have half : readDeclaration (le16Program.tree "le16") = some (false,short.program) :=
    Recovery.read_imports _ (List.mem_append_left _ shortMem)
  have full : readDeclaration (le32Program.tree "le32") = some (false,long.program) :=
    Recovery.read_imports _ (List.mem_append_left _ longMem)
  rw [half,full]
  rfl

end RegScript.Zstd.Prefix.Little
