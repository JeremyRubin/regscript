import Zstd.Sequence.IterSlots

/-! Rejoin the loop or enter the final literal run with the complete
    new prefix. The output cursor advances by both runs, while the
    match budget only decreases by the match length. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {s : Cpu} {v w u t r : Registers} {m a z : RAM}
  {q : SequenceStart} {cmd : CommandView} {pos src tag n room : Nat}

def Block.iterExit (count : Nat) := if count = 0 then 6833+1480 else 6833+958

theorem Block.IterCopied.advance (res : Block.IterCopied domain v u r z pos src tag cmd s)
    (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (workAbove : v 2 ≤ v 10) (inputAbove : v 2 ≤ v 11)
    (outputAbove : v 2 ≤ v 13) (buffers : ResidentBuffers v)
    (region : Block.Region domain u (frameRAM v a) (v 10))
    (positive : 0 < cmd.distance) (fits : pos+cmd.size ≤ v 14)
    (budget : cmd.length ≤ room) (limit : room ≤ v 14)
    (regs : Block.CopyRegs u r (v 10) room n (q.count-1) cmd pos)
    (mem : RestartSlots domain v u (frameRAM v a) z (cmd.next q) cmd.history src tag n pos) :
    ∃ k j final, Block.LoopRegs u j (v 10) (room-cmd.length) (cmd.next q) ∧
      RestartSlots domain v u (frameRAM v a) final (cmd.next q) cmd.history
        (src + if tag = 0 then cmd.literals else 0) tag (n-cmd.literals) (pos+cmd.size) ∧
      (∀ i, i < pos+cmd.size →
        let p := Block.iterIndex pos cmd i
        final (v 13 + i) = if p < pos then z (v 13 + p) else z (src + if tag = 0 then p-pos else 0)) ∧
      Link.AtPC text domain s k (Block.iterExit (cmd.next q).count) j final := by
  obtain ⟨k,b,span,keep,dst,len,bytes,hit⟩ := res
  obtain ⟨position,cb,bits,slots,unchanged⟩ := ctx.iterSlots h workAbove inputAbove outputAbove
    buffers region positive fits regs mem span
  have out := (keep 8 (by decide) rfl (by decide)).trans regs.out
  have stk := (keep 2 (by decide) rfl (by decide)).trans regs.stack
  have := ctx.input.top
  have := ctx.call.output
  have := ctx.call.sp
  have := h.innerTop
  have := h.top
  have := h.fits 2
  have := h.small
  obtain ⟨j,left,space,limit,same,done⟩ :=
    Block.zstdAdvance hit (dst.trans out.symm) len
      ((keep 26 (by decide) rfl (by decide)).trans regs.count)
      ((keep 27 (by decide) rfl (by decide)).trans regs.space)
      ((keep 21 (by decide) rfl (by decide)).trans regs.matchLen) (by omega)
      (fun i lo hi => h.mapped i (by omega) (by omega))
      (pos := pos) (by rw [out]; exact position)
      (fun i lo hi => h.mapped i (by omega) (by omega)) (by rw [out]; exact cb)
      (by omega) (by omega) (fun i lo hi => ctx.input.mapped i (by omega) (by omega))
      (left := cmd.left) (by rw [stk]; exact bits) (by omega) budget (by omega)
  rw [out] at done
  have held (i : Nat) (link : i ≠ 1) (quiet : volatile i = false) (free : i ∉ [19,23,24,27]) :
      j i = r i := by
    refine (same i ?_).trans (keep i link quiet ?_)
    · simp [volatile] at quiet
      simp at free
      simp
      omega
    simp at free
    simp
    omega
  have fixed : Block.Fixed u j := by
    refine ⟨(held 2 (by decide) rfl (by decide)).trans regs.stack,?_⟩
    intro i quiet other free
    have orig := regs.kept i quiet other free
    simp [Block.slots] at free
    rw [held i (by omega) quiet (by simp; omega),orig]
  refine ⟨_,j,_,?_,slots,fun i hi => (unchanged _ (by omega)).trans (bytes i hi),done⟩
  exact ⟨fixed,(held 18 (by decide) rfl (by decide)).trans regs.frame,
    (held 8 (by decide) rfl (by decide)).trans regs.out,
    (held 9 (by decide) rfl (by decide)).trans regs.base,
    (held 26 (by decide) rfl (by decide)).trans regs.count,space,left,limit,
    (held 20 (by decide) rfl (by decide)).trans regs.page,
    (held 25 (by decide) rfl (by decide)).trans regs.width⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
