import ZstdFseWireRead
import ZstdFseLoopStore

/-! The first four bits encode the table log. The high nibble remains
    in the reservoir. Writes to the local frequency array leave every
    byte after the input cursor unchanged. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

open Zstd

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {domain : Nat → Prop} {w t r : Registers} {m a : RAM}
  {input : ByteArray} {base pos : Nat}

theorem inputNibbles (len : size w m = input.size) (nonempty : size w m ≠ 0)
    (bytes : ∀ i, i < input.size → (m (src w m + i)).toNat = byteAt input i) :
    byte w m % 16 = bitRead input 0 4 ∧ byte w m / 16 = bitRead input 4 4 := by
  have first : bitRead input 0 8 = byte w m := by
    have read := bytes 0 (by omega)
    rw [Nat.add_zero] at read
    have word : bitRead input 0 8 = little input 0 1 := (little_eq input 0 1).symm
    rw [word]
    simp [little, byte, readLE, read]
  have halves := wireSplit input 0 4 4
  change bitRead input 0 8 % 16 = bitRead input 0 4 ∧
    bitRead input 0 8 / 16 = bitRead input 4 4 at halves
  rwa [first] at halves

theorem BitCursor.initial (h : Input domain w) (ready : InitReady w m t)
    (len : size w m = input.size) (nonempty : size w m ≠ 0)
    (fits : src w m + size w m < 2^64)
    (stack : w 2 ≤ src w m ∨ src w m + size w m ≤ sp w)
    (away : w 12+4 ≤ src w m ∨ src w m + size w m ≤ w 12)
    (bytes : ∀ i, i < input.size → (m (src w m + i)).toNat = byteAt input i) :
    BitCursor input (src w m) 4 t (initRAM w m) ∧ log w m = bitRead input 0 4 + 5 := by
  have halves := inputNibbles len nonempty bytes
  have := ready.left
  have := ready.srcNext
  have one : input.size - t 9 = 1 := by omega
  refine ⟨⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [one, ready.cached]
  · rw [ready.cached]; decide
  · rw [ready.cached, ready.bits, halves.2]
  · intro i hi
    have := h.top
    rw [one, show t 21 + i = src w m+(1 + i) by omega, initRAM.keep w m _ (by omega) (by omega),
      saved.outside h _ (by omega)]
    exact bytes _ (by omega)
  rw [log, halves.1]

theorem BitCursor.stored (cur : BitCursor input base pos t a)
    (out : StoredFrequency t r) (bounds : StoreBounds t)
    (away : t 20+106 ≤ base ∨ base + input.size ≤ t 20) :
    BitCursor input base pos r (storedFrequency t a) := by
  have left : r 9 = t 9 := by apply out.kept <;> decide
  have ptr : r 21 = t 21 := by apply out.kept <;> decide
  have bits : r 18 = t 18 := by apply out.kept <;> decide
  have cached : r 30 = t 30 := by apply out.kept <;> decide
  refine ⟨cur.fits, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [left]; exact cur.left
  · rw [ptr, left]; exact cur.next
  · rw [left, cached]; exact cur.position
  · rw [cached]; exact cur.cached
  · rw [bits, cached]; exact cur.bits
  intro i hi
  have := cur.next
  have := cur.left
  have := bounds.inside
  rw [ptr, left, storedFrequency.keep (by omega)]
  exact cur.bytes i (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
