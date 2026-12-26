import Zstd.Huffman.IterLiterals
import Zstd.Sequence.IterAdvance

/-! A completed command combines the earlier output, its literal
    bytes and an overlapping match. The next command receives the
    residual Huffman queue and the usual sequence state. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier Emit Zstd.LiteralSource

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def CodedOutput (v : Registers) (z final : RAM) (pos : Nat) (cmd : CommandView)
    (bytes : ByteArray) : Prop :=
  ∀ i, i < pos+cmd.size →
    let p := iterIndex pos cmd i
    some (final (v 13 + i)) = if p < pos then some (z (v 13 + p)) else bytes[p-pos]?

def CodedStep (domain : Nat → Prop) (v u : Registers) (before z : RAM)
    (q : SequenceStart) (cmd : CommandView) (pos room src pc : Nat)
    (tree : Zstd.Huffman) (width : Nat)
    (result : Option (ByteArray × List Segment)) (s : Cpu) : Prop :=
  match result with
  | none => DirectFailure domain v pc s
  | some (bytes,rest) => ∃ k j final nextIdx,
      LoopRegs u j (v 10) (room-cmd.length) (cmd.next q) ∧
      RestartSlots domain v u before final (cmd.next q) cmd.history
        src 2 (remaining rest) (pos+cmd.size) ∧
      Queue domain final (sp u+96) (u 10) (v 10) (v 11) (v 11+v 12)
        tree nextIdx width rest ∧
      Appended .empty bytes final (v 13+pos) cmd.literals ∧
      CodedOutput v z final pos cmd bytes ∧
      Link.AtPC text domain s k (iterExit (cmd.next q).count) j final

variable {domain : Nat → Prop} {s : Cpu} {v w u r t : Registers} {m a z d : RAM}
  {pos : Nat} {cmd : CommandView}

theorem IterHeld.fixed (same : IterHeld r t) (fixed : Fixed u r) : Fixed u t := by
  refine ⟨(same 2 (by decide)).trans fixed.stack,?_⟩
  intro i quiet other free
  refine (same i ?_).trans (fixed.kept i quiet other free)
  simp [volatile] at quiet
  simp [slots] at free
  simp
  omega

theorem IterHeld.matchHeld {b : Registers} (same : IterHeld r t)
    (keep : CopyMatch.Held t b) : CopyMatch.Held r b := by
  intro i link quiet free
  refine (keep i link quiet free).trans (same i ?_)
  simp [volatile] at quiet
  simp at free
  simp
  omega

theorem LiteralChanges.saved {body : List WordEncoding.Byte}
    (changed : LiteralChanges (sp u) (v 13+pos) cmd.literals z d)
    (ctx : LoopFrame domain v m w u a) (h : LiteralEntry domain v m body)
    (bytes : ReturnBytes v u (frameRAM v a) z) :
    ReturnBytes v u (frameRAM v a) d := by
  have := ctx.input.top
  have := ctx.call.sp
  have := h.innerTop
  have := h.top
  have := h.outputAbove
  constructor
  · exact fun i lo hi => (changed i (by omega) (by omega) (by omega)).trans (bytes.spills i lo hi)
  intro i used
  refine (changed i ?_ ?_ ?_).trans (bytes.outer i used)
  all_goals unfold live at used; omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
