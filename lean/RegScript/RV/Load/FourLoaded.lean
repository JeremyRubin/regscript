import RegScript.RV.Load.FourCursors
import RegScript.RV.Load.ReuseArea
import RegScript.RV.Emit.End

namespace RegScript.RVReadLiterals
open RV64 Zstd Zstd.LiteralSource RestrictedC
open RVCopyLiterals (Lane TableMemory PlainAt)
open RVEmitLiterals (Loaded StableSpan EndStream)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

/-- The returned RAM of the four-stream loader is ready for paged
emission. The parser may retain a checked marker after the live lanes. -/
theorem FourLoaded.loaded {r : Registers} {m after : RAM} {f src n sp out base cap work : Nat}
    {tree : Huffman} {ss : List Segment} {tail : ByteArray}
    (result : FourLoaded r m after f src n tree ss tail)
    (layout : Layout r f src n) (room : StreamRoom r f src n)
    (area : ReuseArea r f src n sp out base cap work)
    (table : TableMemory m tree (r 10) work) :
    LoaderWrites r f m after ∧
    readLE after 8 (r 11+8) = tail.size ∧ PlainAt after (readLE after 8 (r 11)) tail 0 tail.size ∧
    ∃ active suffix, ss = active ++ suffix ∧ EndStream (some tree) suffix ∧
      Loaded after sp out (r 13) base cap (r 10) (remaining active) active ∧
      0 < remaining active ∧ remaining active ≤ r 12 := by
  obtain ⟨bytes, count, payload, v, _, _, enough, bound, short, small, total, parsed, streams,
    data, memory⟩ := result
  let old := payloadMemory r m f src n 3 bytes count payload.size
  let width := zstdLiteralProgram.segment count
  have narrow : width < 2^31 := by change (count+3)/4 < 2^31; omega
  have same : Outside (r 13) old after := by
    rw [memory]
    exact Outside.trans (mid := segmentMemory old (r 13) width)
      (fun p hp => segment_outside (by omega)) (v.outside _ _ _)
  have writes := payload_writes (src := src) (n := n) bytes count payload.size same
  have kept := writes.table area table
  have separate := room.source
  have endPtr := layout.endPtr
  have current := data.preserved same room.reader (by omega)
  have fit : src+bytes+payload.size < 2^64 := by omega
  have stable := area.source
  have buffer := area.buffer
  unfold StableSpan at stable
  have back : Backing after sp (r 13) out base cap (src+bytes) payload :=
    ⟨current.compressed, fit, small, by omega, by unfold StableSpan; omega, by omega⟩
  have spans := Four.spans parsed
  have fields := spans.fields old (r 13) fit small short
  dsimp only at fields
  unfold old at fields
  rw [← memory] at fields
  obtain ⟨a, b, c, d, index, segment, avail⟩ := fields
  obtain ⟨ls, suffix, cursors, checked, split, sources⟩ :=
    spans.cursors back a b c d kept.filled enough
  have loaded : Loaded after sp out (r 13) base cap (r 10) count (ls.map (Lane.literal tree)) :=
    .coded (kind := 3) (stream := 0) (avail := width) (segment := width) (work := work)
      ⟨area.emit, kept, cursors, current.mode, .inr rfl, current.length, index, segment,
        narrow, avail, area.frame, area.table, sources⟩
  refine ⟨writes, current.left, current.unread, _, suffix, streams.trans split, checked, ?_⟩
  rw [loaded.remaining]
  exact ⟨loaded, by omega, bound⟩

end RegScript.RVReadLiterals
