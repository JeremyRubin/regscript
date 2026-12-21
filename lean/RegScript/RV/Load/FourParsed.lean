import RegScript.RV.Load.Four

namespace RegScript.RVReadLiterals
open Zstd Zstd.LiteralSource RestrictedC
open RVCopyLiterals (Lane)

set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

private def consPart (i : Jump) (tree : Huffman) (input : ByteArray) (w off : Nat)
    (rest : Nat → Option (List Segment)) : Option (List Segment) := do
  let n ← le input i.offset 2
  let part ← slice input off n
  let bits ← startBits part
  return (Lane.mk part 0 bits w).literal tree :: (← rest (off+n))

private theorem cons_eq (i : Jump) (tree : Huffman) (input : ByteArray) (w off : Nat)
    (rest : Nat → Option (List Segment)) :
    consPart i tree input w off rest = (do
      let a ← i.readPart input off
      return (Lane.mk a.1 0 a.2 w).literal tree :: (← rest (off+a.1.size))) := by
  unfold consPart Jump.readPart
  cases h : le input i.offset 2 with
  | none => rfl
  | some n =>
    simp only [bind, Option.bind]
    cases cut : slice input off n with
    | none => rfl
    | some part =>
      simp only
      cases marked : startBits part with
      | none => rfl
      | some bits =>
        have ok : i.readPart input off = some (part, bits) := by
          simp [Jump.readPart, h, cut, marked]
        have size : n = part.size := Option.some.inj (h.symm.trans (Jump.part_span ok).1)
        rw [size]
        rfl

private def lastPart (tree : Huffman) (input : ByteArray) (count off : Nat) :
    Option (List Segment) := do
  let tail := input.extract off input.size
  let left ← startBits tail
  let w := zstdLiteralProgram.segment count
  guard (3*w < count ∨ left = 0)
  return [(Lane.mk tail 0 left (count-3*w)).literal tree]

private theorem last_eq (tree : Huffman) (input : ByteArray) (count off : Nat) :
    lastPart tree input count off = (do
      let a ← readEnd input count off
      return [(Lane.mk a.1 0 a.2 (count-3*zstdLiteralProgram.segment count)).literal tree]) := by
  simp [lastPart, readEnd, bind, Option.bind_assoc]

/-- The three machine jumps use the same slices as the recursive
reader. The fourth cursor is retained even for an empty last lane. -/
theorem four_payload (input tail : ByteArray) (src count format : Nat) (tree : Huffman)
    (four : format ≠ 0) :
    loadPayload input tail 3 format count (some tree) =
      (readFour input count).map fun f =>
        ((f.lanes src count).map (Lane.literal tree), some tree, tail) := by
  cases format with
  | zero => contradiction
  | succ fmt =>
    let w := zstdLiteralProgram.segment count
    change (do
      let ss ← (do
        guard (6 ≤ count)
        consPart .first tree input w 6 fun b =>
          consPart .second tree input w b fun c =>
            consPart .third tree input w c (lastPart tree input count))
      pure (ss, some tree, tail)) = _
    simp only [cons_eq, last_eq, readFour, bind, Option.bind_assoc, pure, Option.bind_some,
      Option.map_eq_bind, Four.lanes, List.map_cons, List.map_nil]
    rfl

end RegScript.RVReadLiterals
