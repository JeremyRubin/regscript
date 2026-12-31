import VerifierFetch
import Zstd.Sequence.StatesBits
import Zstd.Sequence.StatesRun
import Zstd.Sequence.StatesVerifier

/-! The three shifts in compressed_block select exactly the initial
    indices in the reference decoder. Their order on the stack differs
    from their order on the wire. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM}
  {input : ByteArray} {left fuel ll off ml : Nat}

structure InitialInput (w : Registers) (input : ByteArray) (left ll off ml : Nat) : Prop where
  stack : w 2+88 < 2^64
  frame : w 18+24 < 2^64
  width : w 13 = ll+off+ml
  pos : w 15 = left
  small : left < 2^31
  enough : ll+off+ml ≤ left
  fits : ll+off+ml ≤ 57
  lengths : w 12 = ll
  offsets : w 11 = off
  matchLengths : w 10 = ml
  aligned : stateWord rv w = window input left 0

theorem InitialInput.run (h : InitialInput w input left ll off ml)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+913) w m) :
    let r := initialRegs rv w
    r 31 = left-(ll+off+ml) ∧
    Link.AtPC text domain s (fuel+24) (ZstdPC.block+958) r
      (statesRAM m (w 2) (w 18+24) (Zstd.bitRead input (left-ll) ll)
        (Zstd.bitRead input (left-(ll+off)) off) (Zstd.bitRead input (left-(ll+off+ml)) ml)) := by
  have := h.fits
  have := h.enough
  have a : stateAfterLL rv w = window input left ll := by
    rw [stateAfterLL,h.aligned,h.lengths,window.advance input left 0 (by omega),Nat.zero_add]
  have b : stateAfterOF rv w = window input left (ll+off) := by
    rw [stateAfterOF,a,h.offsets,window.advance input left ll (by omega)]
  have lengths : stateTake rv (window input left 0) ll =
      Zstd.bitRead input (left-ll) ll := by
    have read := window.read (left := left) (width := ll) (used := 0) input (by omega) (by omega)
    rw [Nat.zero_add] at read
    exact read
  have offsets : stateTake rv (window input left ll) off =
      Zstd.bitRead input (left-(ll+off)) off :=
    window.read input (by omega) (by omega)
  have matchLengths : stateTake rv (window input left (ll+off)) ml =
      Zstd.bitRead input (left-(ll+off+ml)) ml :=
    window.read input (by omega) (by omega)
  have run := zstd_sequence_states.run verifier_image hit h.stack h.frame
  rw [a,b,h.aligned,h.lengths,h.offsets,h.matchLengths,lengths,offsets,matchLengths] at run
  have count := (initialRegs.values rv w).1
  rw [h.pos,h.width,wordDifference h.enough h.small] at count
  exact ⟨count,run⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
