import Zstd.Sequence.IterCopy

/-! Only the local copy slots, the literal cursor, the output position
    and the output range change between two sequence iterations. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {domain : Nat → Prop} {v w u t r : Registers} {m a z initial copied : RAM}
  {q : SequenceStart} {cmd : CommandView} {pos src tag n room : Nat}

/-- A copy may spill, update the literal descriptor and cursors,
    and write the output. The sequence fields and tables stay live. -/
def Block.CopyChanges (v u : Registers) (before after : RAM) : Prop :=
  ∀ i, (i < Block.sp u+8 ∨ Block.sp u+16 ≤ i) →
    (i < Block.sp u+24 ∨ Block.sp u+40 ≤ i) →
    (i < Block.sp u+96 ∨ Block.sp u+104 ≤ i) →
    (i < Block.sp u+108 ∨ Block.sp u+188 ≤ i) →
    (i < v 13 ∨ v 13+v 14 ≤ i) → after i = before i

theorem LoopFrame.iterSlots {nextSrc : Nat} (ctx : LoopFrame domain v m w u a)
    (h : DirectEntry domain v) (workAbove : v 2 ≤ v 10) (inputAbove : v 2 ≤ u 11)
    (outputAbove : v 2 ≤ v 13)
    (inputSep : v 13+v 14 ≤ u 11 ∨ u 11+u 12 ≤ v 13)
    (workSep : v 13+v 14 ≤ v 10 ∨ v 10+5120 ≤ v 13)
    (region : Block.Region domain u initial (v 10)) (fits : pos+cmd.size ≤ v 14)
    (mem : RestartSlots domain v u (frameRAM v a) z (cmd.next q) cmd.history src tag n pos)
    (changes : Block.CopyChanges v u z copied)
    (ptr : readLE copied 8 (Block.sp u+96) = nextSrc)
    (cnt : readLE copied 4 (Block.sp u+108) = n-cmd.literals) :
    let final := storeLE copied 4 (u 13+8) (pos+cmd.size)
    readLE copied 4 (u 13+8) = pos ∧ readLE copied 8 (u 13+160) = 0 ∧
    readLE copied 8 (Block.sp u+40) = cmd.left ∧
    RestartSlots domain v u (frameRAM v a) final (cmd.next q) cmd.history
      nextSrc tag (n-cmd.literals) (pos+cmd.size) ∧
    ∀ i, v 2 ≤ i → final i = copied i := by
  intro final
  have := ctx.input.top
  have := ctx.call.sp
  have := ctx.call.state
  have := ctx.call.output
  have := h.innerTop
  have := h.top
  have := h.small
  have := region.below
  have := region.room
  have small : pos+cmd.size < 2^32 := by omega
  have load (i : Nat) (lo : Block.sp u+40 ≤ i) (hi : i < v 2)
      (free : i < Block.sp u+96 ∨ Block.sp u+188 ≤ i) : copied i = z i :=
    changes i (by omega) (by omega) (by omega) (by omega) (by omega)
  have unchanged (i : Nat) (skip : i < u 13+8 ∨ u 13+12 ≤ i)
      (spill : i < Block.sp u+8 ∨ Block.sp u+16 ≤ i)
      (dispatch : i < Block.sp u+24 ∨ Block.sp u+40 ≤ i)
      (ptr : i < Block.sp u+96 ∨ Block.sp u+104 ≤ i)
      (cursors : i < Block.sp u+108 ∨ Block.sp u+188 ≤ i)
      (out : i < v 13 ∨ v 13+v 14 ≤ i) :
      final i = z i :=
    (store_outside _ _ _ _ _ skip).trans (changes i spill dispatch ptr cursors out)
  have keep : Block.RestartKept v u z final := by
    constructor <;> intros <;> apply unchanged <;> omega
  have saved : ReturnBytes v u (frameRAM v a) final := by
    constructor
    · intro i lo hi
      exact (unchanged i (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans (mem.saved.spills i lo hi)
    intro i used
    have inside := used
    unfold live at inside
    exact (unchanged i (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans (mem.saved.outer i used)
  have out : LoopOutput domain v u final (pos+cmd.size) := by
    refine ⟨mem.out.fits,mem.out.mapped,(read_same _ _ ?_).trans mem.out.base,
      read_store _ _ _ _ small,(read_same _ _ ?_).trans mem.out.size,
      (read_same _ _ ?_).trans mem.out.tape,(read_same _ _ ?_).trans mem.out.callback⟩
    all_goals exact fun i lo hi => keep.out i (by omega) (by omega) (by omega)
  refine ⟨(read_same _ _ ?_).trans mem.out.position,(read_same _ _ ?_).trans mem.out.callback,
    (read_same _ _ ?_).trans mem.left,⟨saved,out,keep.state mem.state,keep.history mem.history,
      (read_same _ _ ?_).trans mem.left,(read_same _ _ ?_).trans ptr,
      (read_same _ _ ?_).trans mem.kind,(read_same _ _ ?_).trans cnt,
      fun i hi => (keep.input _ (by omega) (by omega)).trans (mem.input i hi),
      ⟨mem.rom.mapped,?_⟩⟩,?_⟩
  · exact fun i lo hi => load i (by omega) (by omega) (by omega)
  · exact fun i lo hi => load i (by omega) (by omega) (by omega)
  · exact fun i lo hi => load i (by omega) (by omega) (by omega)
  · exact fun i lo hi => keep.stack i (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact fun i lo hi => store_outside _ _ _ _ _ (by omega)
  · exact fun i lo hi => keep.stack i (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact fun i lo hi => store_outside _ _ _ _ _ (by omega)
  · intro i hi
    rw [keep.below _ (by omega)]
    exact mem.rom.bytes i hi
  exact fun i lo => store_outside _ _ _ _ _ (by omega)

def Block.iterDone (v u r : Registers) (z : RAM) (pos src tag : Nat) (cmd : CommandView) :=
  storeLE (Block.iterRAM v r z pos src tag cmd) 4 (u 13+8) (pos+cmd.size)

theorem DirectFirst.iterSlots (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (workAbove : v 2 ≤ v 10) (inputAbove : v 2 ≤ v 11)
    (outputAbove : v 2 ≤ v 13)
    (buffers : ResidentBuffers v)
    (region : Block.Region domain u (frameRAM v a) (v 10))
    (positive : 0 < cmd.distance) (fits : pos+cmd.size ≤ v 14)
    (regs : Block.CopyRegs u r (v 10) room n (q.count-1) cmd pos)
    (mem : RestartSlots domain v u (frameRAM v a) z (cmd.next q) cmd.history src tag n pos)
    (span : Block.LiteralSpan domain r z (v 13) pos cmd.literals src tag) :
    let copied := Block.iterRAM v r z pos src tag cmd
    let final := Block.iterDone v u r z pos src tag cmd
    readLE copied 4 (u 13+8) = pos ∧ readLE copied 8 (u 13+160) = 0 ∧
    readLE copied 8 (Block.sp u+40) = cmd.left ∧
    RestartSlots domain v u (frameRAM v a) final (cmd.next q) cmd.history
      (src + if tag = 0 then cmd.literals else 0) tag (n-cmd.literals) (pos+cmd.size) ∧
    ∀ i, v 2 ≤ i → final i = copied i := by
  have := ctx.input.top
  have := ctx.call.sp
  have := ctx.body
  have := ctx.endPtr
  have := regs.stack
  have := h.innerTop
  have := h.top
  have := buffers.input
  have ptr := span.pointer
  have cnt := span.remaining (by rw [regs.stack,regs.available,mem.remaining])
  rw [regs.stack] at ptr
  rw [regs.stack,regs.available] at cnt
  have kept (i : Nat) (lo : Block.sp u+96 ≤ i) (hi : i < Block.sp u+112) :
      Block.iterRAM v r z pos src tag cmd i =
        Block.literalRAM r z (v 13+pos) src cmd.literals tag i :=
    Block.iterRAM.keep _ _ _ _ _ _ positive i (by omega) (by omega)
  refine ctx.loopFrame.iterSlots h workAbove (by omega) outputAbove (by omega) buffers.work
    region fits mem ?_ ((read_same _ _ ?_).trans ptr) ((read_same _ _ ?_).trans cnt)
  · intro i spill dispatch pointer cursors output
    exact Block.iterRAM.outside span positive i (by omega) (by omega) (by omega) (by omega)
      (by omega)
  all_goals exact fun i lo hi => kept i (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
