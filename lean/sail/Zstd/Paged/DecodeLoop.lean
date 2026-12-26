import Zstd.Paged.DecodeState
import Zstd.Paged.DecodeCode

/-! The loop retains the output pointer, register constants and the
    position in the input. A nested call keeps all these in saved
    registers. Only the cursor length lives in a volatile register
    at the loop head. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure Core (w t : Registers) : Prop extends Fixed w t where
  out : t 8 = w 13
  three : t 21 = 3
  high : t 23 = 2^64-131072
  low : t 24 = 2^64-131080

structure Loop (w t : Registers) (data len count : Nat) : Prop extends Core w t where
  src : t 19 = data
  rest : t 12 = len
  blocks : t 22 = count

def kind (x : Nat) := x/2%4
def size (x : Nat) := x/8
def payload (x : Nat) := if kind x = 1 then 1 else size x
def limit (cap pos : Nat) := min (cap-pos) 16384

def Valid (x len count : Nat) :=
  count ≠ 0 ∧ 3 ≤ len ∧ kind x ≠ 3 ∧ 0 < size x ∧ size x ≤ 16384 ∧ payload x ≤ len-3

structure Chunk (w t : Registers) (data len count x bound : Nat) : Prop extends Core w t where
  src : t 19 = data+3
  rest : t 9 = len-3
  blocks : t 22 = count
  sizeReg : t 18 = size x
  kindReg : t 25 = kind x
  last : t 26%2 = x%2
  bytes : t 27 = payload x
  maxBytes : t 20 = bound

structure Span (domain : Nat → Prop) (data len : Nat) : Prop where
  ptr : data ≠ 0
  fits : data+len < 2^64
  mapped : Mapped domain len data

structure Position (w : Registers) (z : RAM) (cap pos : Nat) : Prop where
  size : readLE z 4 (w 13+12) = cap
  position : readLE z 4 (w 13+8) = pos
  fits : pos ≤ cap

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}
variable {x data len count bound pos : Nat}

theorem Core.update {i value : Nat} (core : Core w t)
    (allowed : i ∈ [1,9,10,11,12,13,14,18,19,20,22,25,26,27]) :
    Core w (put t i value) := by
  have other : i ≠ 8 ∧ i ≠ 21 ∧ i ≠ 23 ∧ i ≠ 24 ∧
      (i ∈ decodeSlots.map Prod.fst ∨ volatile i = true) := by
    simp [decodeSlots,volatile] at *
    omega
  refine ⟨core.toFixed.update other.2.2.2.2, ?_, ?_, ?_, ?_⟩
  all_goals rw [put,if_neg (by omega)]
  · exact core.out
  · exact core.three
  · exact core.high
  exact core.low

theorem Core.call (core : Core w t) (hold : Restores t u) : Core w u :=
  ⟨core.toFixed.call hold, (hold 8 (by decide) rfl).trans core.out,
    (hold 21 (by decide) rfl).trans core.three, (hold 23 (by decide) rfl).trans core.high,
    (hold 24 (by decide) rfl).trans core.low⟩

theorem Chunk.call (chunk : Chunk w t data len count x bound)
    (hold : Restores t u) : Chunk w u data len count x bound := by
  refine ⟨chunk.toCore.call hold, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hold 19 (by decide) rfl).trans chunk.src
  · exact (hold 9 (by decide) rfl).trans chunk.rest
  · exact (hold 22 (by decide) rfl).trans chunk.blocks
  · exact (hold 18 (by decide) rfl).trans chunk.sizeReg
  · exact (hold 25 (by decide) rfl).trans chunk.kindReg
  · rw [hold 26 (by decide) rfl, chunk.last]
  · exact (hold 27 (by decide) rfl).trans chunk.bytes
  exact (hold 20 (by decide) rfl).trans chunk.maxBytes

theorem Valid.bytes (h : Valid x len count) : payload x ≤ len-3 := h.2.2.2.2.2
theorem Valid.size (h : Valid x len count) : Decode.size x ≤ 16384 := h.2.2.2.2.1

theorem Span.tail (span : Span domain data len) (valid : Valid x len count) :
    Span domain (data+3+payload x) (len-3-payload x) := by
  have := span.fits
  have := valid.2.1
  have := valid.bytes
  exact ⟨by omega, by omega, fun i lo hi => span.mapped i (by omega) (by omega)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
