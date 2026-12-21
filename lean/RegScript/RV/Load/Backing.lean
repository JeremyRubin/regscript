import RegScript.RV.Load.FourFields
import RegScript.RV.Emit.Parsed

namespace RegScript.RVReadLiterals
open RV64 RestrictedC Zstd
open RVCopyLiterals (Lane LaneAt PlainAt Cursors)
open RVEmitLiterals (StableSpan EndStream)

set_option maxRecDepth 16384
set_option maxHeartbeats 1300000

structure Backing (m : RAM) (sp lit out base cap src : Nat) (input : ByteArray) : Prop where
  bytes : PlainAt m src input 0 input.size
  fits : src+input.size < 2^64
  small : input.size ≤ 4000000
  source : src+input.size ≤ lit ∨ lit+92 ≤ src
  stable : StableSpan sp out src input.size
  buffer : src+input.size ≤ base ∨ base+cap ≤ src

def lane (src off width : Nat) (a : ByteArray × Nat) :=
  Lane.mk a.1 (src+off) a.2 width

theorem Span.laneAt {m : RAM} {sp lit out base cap src off i : Nat}
    {input : ByteArray} {a : ByteArray × Nat} (h : Span input off a)
    (back : Backing m sp lit out base cap src input)
    (cursor : CursorAt m lit i (src+off) a.2) (index : i < 4)
    (width : Nat) (positive : 0 < width) :
    LaneAt m sp lit base cap i (lane src off width a) := by
  have endPtr := back.fits
  have size := back.small
  have apart := back.source
  have stack := back.stable.1
  have buffer := back.buffer
  have extent := h.bound
  obtain ⟨backed, small⟩ := marker_bounds h.marker (by omega)
  refine ⟨index, positive, ?_, backed, small, ?_, ?_, ?_, cursor.address, cursor.count, ?_⟩
  all_goals dsimp only [lane]
  all_goals first | omega | skip
  intro j hj
  have eq := back.bytes.2 (off+j) (by omega)
  rw [Nat.zero_add, getElem?_pos _ _ (by omega)] at eq
  have b : a.1[j] = input[off+j]'(by omega) := by
    have e := congrArg (fun p : ByteArray => p[j]?) h.bytes
    change a.1[j]? = (input.extract off (off+a.1.size))[j]? at e
    rw [getElem?_pos a.1 j hj, getElem?_pos (input.extract off (off+a.1.size)) j
      (by rw [ByteArray.size_extract]; omega),
      ByteArray.getElem_extract] at e
    exact Option.some.inj e
  rw [byteAt, getElem?_pos a.1 j hj, b, Nat.add_assoc, ← Option.some.inj eq]
  rfl

theorem Span.stable {m : RAM} {sp lit out base cap src off : Nat}
    {input : ByteArray} {a : ByteArray × Nat} (h : Span input off a)
    (back : Backing m sp lit out base cap src input) (width : Nat) :
    StableSpan sp out (lane src off width a).base (lane src off width a).input.size := by
  have extent := h.bound
  have space := back.stable
  unfold StableSpan at space ⊢
  dsimp only [lane]
  omega

end RegScript.RVReadLiterals
