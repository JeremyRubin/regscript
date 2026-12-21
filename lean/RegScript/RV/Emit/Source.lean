import RegScript.RV.Copy.Suffix
import RegScript.RV.Copy.Layout

namespace RegScript.RVEmitLiterals
open RV64 Zstd Zstd.LiteralSource
open RVCopyLiterals (PlainAt TableMemory Layout Lane Cursors)

/-- A source that is needed across page changes must survive both the
stack saves and updates of the output record. -/
def StableSpan (sp out src n : Nat) : Prop :=
  (src+n ≤ sp ∨ sp+112 ≤ src) ∧ (src+n ≤ out ∨ out+184 ≤ src)

/-- All slots can be reused, including slots preceding this fragment.
Keep backing bytes disjoint from the whole physical allocation. -/
structure Flat (m : RAM) (sp out lit base cap src len left kind : Nat) : Prop where
  pointer : readLE m 8 lit = src
  mode : readLE m 4 (lit+8) = kind
  count : readLE m 4 (lit+12) = left
  stable : StableSpan sp out src len
  buffer : src+len ≤ base ∨ base+cap ≤ src
  record : src+len ≤ lit ∨ lit+92 ≤ src

structure Entropy (m : RAM) (sp out lit base cap header work stream avail segment left kind : Nat)
    (tree : Huffman) (ls : List Lane) : Prop where
  layout : Layout sp lit header work base cap
  table : TableMemory m tree header work
  cursors : Cursors m sp lit base cap segment stream left avail ls
  mode : readLE m 4 (lit+8) = kind
  compressed : kind = 2 ∨ kind = 3
  count : readLE m 4 (lit+12) = left
  index : readLE m 4 (lit+80) = stream
  width : readLE m 4 (lit+84) = segment
  small : segment < 2^31
  balance : readLE m 4 (lit+88) = avail
  frame : StableSpan sp out header 12
  huffman : StableSpan sp out (work+5120) 4096
  sources : ∀ l ∈ ls, StableSpan sp out l.base l.input.size

inductive Loaded (m : RAM) (sp out lit base cap header : Nat) :
    Nat → List Segment → Prop
  | empty (count : readLE m 4 (lit+12) = 0) : Loaded m sp out lit base cap header 0 []
  | plain {src left offset : Nat} {bytes : ByteArray}
      (raw : Flat m sp out lit base cap src left left 0)
      (fits : src+left < 2^64) (backed : PlainAt m src bytes offset left) :
      Loaded m sp out lit base cap header left [⟨.plain bytes offset, left⟩]
  | repeated {src left : Nat} {value : UInt8}
      (rle : Flat m sp out lit base cap src 1 left 1) (byte : m src = value) :
      Loaded m sp out lit base cap header left [⟨.repeated value, left⟩]
  | coded {work stream avail segment left kind : Nat} {tree : Huffman} {ls : List Lane}
      (input : Entropy m sp out lit base cap header work stream avail segment left kind tree ls) :
      Loaded m sp out lit base cap header left (ls.map (Lane.literal tree))

theorem Loaded.count {m : RAM} {sp out lit base cap header left : Nat} {ss : List Segment}
    (h : Loaded m sp out lit base cap header left ss) :
    readLE m 4 (lit+12) = left := by
  cases h with
  | empty count => exact count
  | plain raw _ _ => exact raw.count
  | repeated rle _ => exact rle.count
  | coded input => exact input.count

end RegScript.RVEmitLiterals
