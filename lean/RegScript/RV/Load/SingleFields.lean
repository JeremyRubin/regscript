import RegScript.RV.Load.Single

namespace RegScript.RVReadLiterals
open RV64 Zstd

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem marker_bounds {payload : ByteArray} {bits : Nat}
    (ok : startBits payload = some bits) (small : payload.size ≤ 4000000) :
    bits ≤ 8*payload.size ∧ bits < 2^31 := by
  unfold startBits at ok
  cases last : payload[payload.size-1]? with
  | none => simp [last] at ok
  | some x =>
    have present : payload.size-1 < payload.size := by
      by_cases h : payload.size-1 < payload.size
      · exact h
      rw [getElem?_neg payload (payload.size-1) h] at last
      contradiction
    by_cases zero : x = 0
    · simp [last, zero, guard, failure] at ok
    have nz : x.toNat ≠ 0 := fun h => zero (UInt8.toNat_inj.mp h)
    have bound : x.toNat.log2 < 8 := (Nat.log2_lt nz).mpr x.toNat_lt
    simp [last, guard, zero] at ok
    omega

/-- Stream setup changes neither the reader nor the input it describes.
Preserve both the live literal bytes and the sequence suffix. -/
theorem CodedInput.preserved {m after : RAM} {input lit src kind count : Nat} {payload tail : ByteArray}
    (before : CodedInput m input lit src kind count payload tail)
    (same : ∀ p, p < lit+16 ∨ lit+92 ≤ p → after p = m p)
    (records : input+16 ≤ lit ∨ lit+92 ≤ input)
    (source : src+payload.size+tail.size ≤ lit ∨ lit+92 ≤ src) :
    CodedInput after input lit src kind count payload tail := by
  have ptr : readLE after 8 input = src+payload.size :=
    (read_same _ _ fun p _ _ => same _ (by omega)).trans before.cursor
  refine ⟨(read_same _ _ fun p _ _ => same _ (by omega)).trans before.mode,
    (read_same _ _ fun p _ _ => same _ (by omega)).trans before.length,
    ⟨before.compressed.1, ?_⟩, ptr,
    (read_same _ _ fun p _ _ => same _ (by omega)).trans before.left,
    ⟨before.unread.1, ?_⟩⟩
  · intro i hi
    rw [same _ (by omega)]
    exact before.compressed.2 i hi
  · intro i hi
    have bytes := before.unread.2 i hi
    rw [before.cursor] at bytes
    rw [ptr, same _ (by omega)]
    exact bytes

/-- Read back all five fields written by the single-stream path. -/
theorem single_fields {m : RAM} {lit src count bits : Nat} {payload : ByteArray}
    (ok : startBits payload = some bits) (small : payload.size ≤ 4000000)
    (short : count < 2^31) (fits : src < 2^64) :
    let after := singleMemory m lit src count payload
    readLE after 8 (lit+16) = src ∧ readLE after 4 (lit+24) = bits ∧
    readLE after 4 (lit+80) = 0 ∧ readLE after 4 (lit+84) = count ∧
    readLE after 4 (lit+88) = count := by
  have := (marker_bounds ok small).2
  intro after
  unfold after singleMemory
  rw [ok, startMemory, segmentMemory]
  refine ⟨?_, read_store _ _ _ _ (by omega), ?_, ?_, ?_⟩
  · rw [read_other _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ fits
  · iterate 4 rw [read_other _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  · iterate 3 rw [read_other _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · iterate 2 rw [read_other _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)

end RegScript.RVReadLiterals
