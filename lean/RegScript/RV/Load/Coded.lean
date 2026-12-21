import RegScript.RV.Load.Layout
import RegScript.RV.Load.Sizes

namespace RegScript.RVReadLiterals
open RV64 RestrictedC

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def countedMemory (r : Registers) (m : RAM) (f src left kind bytes count : Nat) :=
  storeLE (consume (initialMemory r m f kind) (r 11) src left bytes) 4 (r 13+12) count

theorem coded_bounds {format : Nat} (limit : format < 4) :
    let bytes := zstdLiteralProgram.compressedBytes format
    3 ≤ bytes ∧ bytes ≤ 5 := by
  intro bytes
  change 3 ≤ (if format < 2 then 3 else format+2) ∧ (if format < 2 then 3 else format+2) ≤ 5
  split <;> omega

/-- Both Huffman modes check the regenerated size and compressed extent
before consuming the payload. At this point the count has been stored. -/
theorem drive_coded_header {r : Registers} {m : RAM} {f src left : Nat} (k : Nat)
    (layout : Layout r f src left) (length : readLE m 8 (r 11+8) = left)
    (pointer : readLE m 8 (r 11) = src) :
    let kind := (m src).toNat%4
    let format := (m src).toNat/4%4
    let bytes := zstdLiteralProgram.compressedBytes format
    let word := readLE m bytes src
    let count := regenerated word bytes
    let size := compressed word bytes
    let ok := 0 < count ∧ count ≤ r 12 ∧ size ≤ left-bytes
    1 < kind → bytes ≤ left →
    ∃ j t, k ≤ j ∧ (linked readLiteralsBytes (k+63) r).drive m =
      (execute rv code j (if ok then 78 else 127) t).drive
        (countedMemory r m f src left kind bytes count) ∧
      t 2 = f ∧ t 8 = format ∧ t 10 = r 10 ∧ t 11 = r 11 ∧ t 13 = r 13 ∧
      t 14 = src+bytes ∧ t 15 = kind ∧ t 17 = left-bytes ∧
      (ok → t 20 = size) ∧ ∀ i, fixed i → t i = r i := by
  intro kind format bytes word count size ok coded enough
  have limit : format < 4 := Nat.mod_lt _ (by decide)
  have bounds : 3 ≤ bytes ∧ bytes ≤ 5 := coded_bounds limit
  have backed := layout.backed
  have space := layout.lit
  have away := layout.source
  obtain ⟨j, t, budget, start, width, sp, reader, cap, record, mode, ptr, remaining,
      frame, fmt, keep⟩ :=
    drive_checked_header (k+35) layout.room layout.stack layout.record (by omega)
      length (by omega) pointer layout.stable (by omega)
  rw [if_pos coded, if_pos coded] at width
  rw [if_pos coded, if_neg (Nat.not_lt.mpr enough), if_pos coded, ← initialMemory] at start
  let initial := initialMemory r m f kind
  obtain ⟨l, u, spare, header, data, scale, bits, next, avail, same⟩ :=
    drive_word (m := initial) (bytes := bytes) (format := format) (j-24)
      ptr remaining reader (fmt coded) limit width rfl enough layout.record layout.endPtr (by omega)
  rw [show j-24+24 = j by omega] at header
  have value : u 5 = word := data.trans (layout.header kind enough)
  have saved (i : Nat) (h : fixed i ∨ i = 2 ∨ i = 8 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 15) :
      u i = t i := by
    unfold fixed at h
    exact same i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  obtain ⟨a, v, time, step, _, payload, stable⟩ :=
    drive_sizes (l-11) (consume initial (r 11) src left bytes) value scale bits
      ((saved 12 (by simp)).trans cap) ((saved 13 (by simp)).trans record) avail
      bounds (layout.fits 12) space
  rw [show l-11+11 = l by omega] at step
  have kept (i : Nat) (h : fixed i ∨ i = 2 ∨ i = 8 ∨ i = 10 ∨ i = 11 ∨ i = 13 ∨ i = 15) :
      v i = t i := by
    unfold fixed at h
    exact (stable i (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (saved i (by unfold fixed; omega))
  refine ⟨a, v, by omega, start.trans (header.trans step),
    (kept 2 (by simp)).trans sp, (kept 8 (by simp)).trans (fmt coded),
    (kept 10 (by simp)).trans frame, (kept 11 (by simp)).trans reader,
    (kept 13 (by simp)).trans record, ?_, (kept 15 (by simp)).trans mode, ?_, payload,
    fun i hi => (kept i (.inl hi)).trans (keep i hi)⟩
  · exact (stable 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans next
  · exact (stable 17 (by decide) (by decide) (by decide) (by decide) (by decide)).trans avail

end RegScript.RVReadLiterals
