import RegScript.CSource.Clang.Access
import RegScript.CSource.Memory.Placement

namespace RegScript.CSource.Clang.LiteralPointer
open RestrictedC (runInput)
open RestrictedC.Verifier (Program)
open CellWrite (Pointer Placement)

/-- A short input returns a null pointer. Overflow has no evaluation. -/
private def take (addr left n : Nat) : Option UInt64 :=
  match runInput n Zstd.Native.inputOps addr left none with
  | none => some 0
  | some (saved,next,_) => do
    guard (saved < 2^64 ∧ next < 2^64)
    return saved.toUInt64

/-- The final two statements of the LP64 raw and RLE branch, after
the header and literal limit checks. -/
private def finish (addr left : Nat) (kind count : UInt32) : Program → Option Bool
  | ⟨"read_literals",_,_,_,.block xs⟩ => do
    let .branch _ (.block raw) _ ← xs[3]? | none
    let [.eval (.op "=" "const uint8_t *"
        (.arrow "plain" "const uint8_t *" (.load (.param "lit" "Literals *")))
        (.call "const uint8_t *" (.convert .function "const uint8_t *(*)(Input *, size_t)"
          (.fn "take" "const uint8_t *(Input *, size_t)"))
          [.load (.param "in" "Input *"), .convert .integral "size_t" (.cond "unsigned int"
            (.load (.arrow "kind" "unsigned int" (.load (.param "lit" "Literals *"))))
            (.convert .integral "unsigned int" (.num 1 "int"))
            (.load (.arrow "left" "unsigned int" (.load (.param "lit" "Literals *")))))])),
        .ret (.convert .truth "_Bool" (.op "!=" "int"
          (.load (.arrow "plain" "const uint8_t *" (.load (.param "lit" "Literals *"))))
          (.convert .bit "const uint8_t *" .null)))] := raw.drop 6 | none
    let n := if kind = 0 then count.toNat else 1
    let plain ← take addr left n
    return plain != 0
  | _ => none

def check (addr left : Nat) (kind count : UInt32) : Option Bool := do
  let (_,program) ← readDeclaration Zstd.Recovery.imports[12].source
  finish addr left kind count program

/-- Every placement gives the payload-fit test of LiteralSource.load_flat.
A zero-length raw request can retain a nonnull one-past pointer. -/
theorem check_eq {cap : Nat → Nat} (l : Placement cap) (p : Pointer) (left : Nat)
    (kind count : UInt32) (backed : p.offset + left ≤ cap p.block) :
    check (l.addr p) left kind count =
      some (decide ((if kind = 0 then count.toNat else 1) ≤ left)) := by
  have mem := List.getElem_mem (l := Zstd.Recovery.imports) (n := 12) (by decide)
  rw [check,Zstd.Recovery.read_imports _ (List.mem_append_left _ mem)]
  let n := if kind = 0 then count.toNat else 1
  change (do return (← take (l.addr p) left n) != 0) = some (decide (n ≤ left))
  rw [take,Zstd.Native.take_cursor]
  by_cases short : n > left
  · rw [if_pos short,decide_eq_false (by omega)]
    rfl
  · have lo := l.nonnull p.block
    have hi := l.fits p.block
    have width : l.addr p < 2^64 ∧ l.addr p + n < 2^64 := by unfold Placement.addr; omega
    have live : (l.addr p).toUInt64 ≠ 0 := by
      rw [Ne,← UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' width.1,UInt64.toNat_zero]
      unfold Placement.addr
      omega
    simp only [if_neg short,guard,if_pos width,bind,Option.bind_some,pure,
      decide_eq_true (show n ≤ left by omega),bne_iff_ne.mpr live]

/-- Once the raw or repeated header passes, the imported return value
agrees with the decoder's decision to create its literal segment. -/
theorem load_eq {cap : Nat → Nat} (l : Placement cap) (p : Pointer) (input : ByteArray)
    (limit : UInt32) (prior : Option Zstd.Huffman) (backed : p.offset + input.size ≤ cap p.block) :
    let first := Zstd.byteAt input 0
    let kind := first%4
    let width := RestrictedC.zstdLiteralProgram.rawBytes (first/4%4)
    let count := Zstd.little input 0 width / (if width = 1 then 8 else 16)
    kind ≤ 1 → 1 ≤ width ∧ width ≤ 3 → width ≤ input.size → count ≤ limit.toNat →
      check (l.addr (p.add width)) (input.size-width) kind.toUInt32 count.toUInt32 =
        some (Zstd.LiteralSource.load input limit.toNat prior).isSome := by
  intro first kind width count flat bounds enough allowed
  have ok := Zstd.LiteralSource.load_flat input limit.toNat prior flat bounds enough
  have raw : kind.toUInt32 = 0 ↔ kind = 0 := by
    have fit : kind < 2^32 := by omega
    rw [← UInt32.toNat_inj,UInt32.toNat_ofNat_of_lt' fit,UInt32.toNat_zero]
  have small : count < 2^32 := Nat.lt_of_le_of_lt allowed limit.toNat_lt
  rw [check_eq l _ _ _ _ (by simp only [Pointer.add]; omega),ok]
  simp only [raw,UInt32.toNat_ofNat_of_lt' small]
  by_cases fits : (if kind = 0 then count else 1) ≤ input.size - width
  · rw [if_pos (And.intro allowed fits),decide_eq_true fits]; rfl
  · rw [if_neg (mt And.right fits : ¬ (count ≤ limit.toNat ∧
      (if kind = 0 then count else 1) ≤ input.size - width)),decide_eq_false fits]; rfl

end RegScript.CSource.Clang.LiteralPointer
