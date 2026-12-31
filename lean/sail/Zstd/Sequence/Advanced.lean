import Zstd.Sequence.MatchSlots
import Zstd.Sequence.Advance

/-! After the first direct command the output position counts both
    runs. Only the match is deducted from the room reserved for
    matches. The new count selects the loop head or final check. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {domain : Nat → Prop} {s : Cpu} {v u w t r : Registers} {m a z : RAM}
  {q : SequenceStart} {cmd : CommandView} {f : RunForm} {n tag : Nat} {data : List Byte}

def CommandView.size (cmd : CommandView) := cmd.literals+cmd.length

def CommandView.next (cmd : CommandView) (q : SequenceStart) : SequenceStart :=
  ⟨q.input,q.tables,cmd.ll,cmd.off,cmd.ml,cmd.left,q.count-1⟩

def advancedRAM (v u r : Registers) (z : RAM) (f : RunForm) (tag : Nat) (cmd : CommandView) :=
  storeLE (matchRAM v r z f tag cmd) 4 (u 13+8) cmd.size

structure AdvancedSlots (v u : Registers) (before after : RAM) (literals : Nat)
    (cmd : CommandView) : Prop where
  saved : ReturnBytes v u before after
  remaining : readLE after 4 (Block.sp u+108) = literals-cmd.literals
  position : readLE after 4 (u 13+8) = cmd.size

theorem DirectFirst.advanced (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (above : v 2 ≤ v 13)
    (ok : Block.CopyBounds n (v 14) cmd)
    (slots : MatchSlots v u (frameRAM v a) (matchRAM v r z f tag cmd) cmd.left (n-cmd.literals))
    (bytes : OutputCommand v (matchRAM v r z f tag cmd) data tag cmd) :
    let b := advancedRAM v u r z f tag cmd
    AdvancedSlots v u (frameRAM v a) b n cmd ∧ OutputCommand v b data tag cmd := by
  have := ctx.input.top
  have := ctx.call.sp
  have := ctx.call.output
  have := h.innerTop
  have := h.top
  have := h.small
  have := ok.fit
  have := ok.literal
  have := ok.matchLen
  have small : cmd.size < 2^32 := by unfold CommandView.size; omega
  intro b
  refine ⟨⟨⟨?_,?_⟩,?_,read_store _ _ _ _ small⟩,?_⟩
  · intro i lo hi
    exact (store_outside _ _ _ _ _ (by omega)).trans (slots.saved.spills i lo hi)
  · intro i used
    have inside := used
    unfold live at inside
    exact (store_outside _ _ _ _ _ (by omega)).trans (slots.saved.outer i used)
  · refine (read_same _ _ ?_).trans slots.remaining
    exact fun i lo hi => store_outside _ _ _ _ _ (by omega)
  intro i hi
  obtain ⟨y,get,val⟩ := bytes i hi
  refine ⟨y,get,?_⟩
  rw [show b = advancedRAM v u r z f tag cmd from rfl,advancedRAM,store_outside _ _ _ _ _ (by omega)]
  exact val

def DirectAdvanced (domain : Nat → Prop) (v : Registers) (m : RAM) (n : Nat)
    (q : SequenceStart) (cmd : CommandView) (f : RunForm) (tag : Nat)
    (data : List Byte) (s : Cpu) : Prop :=
  ∃ w u t a r z k b, DirectFirst domain v m w u t a ∧
    Block.Region domain u (frameRAM v a) (v 10) ∧
    Block.CopyBounds n (v 14) cmd ∧
    Block.CopyRegs u r (v 10) (v 14-n) n (q.count-1) cmd ∧
    Block.CopySlots domain v u (frameRAM v a) z q n cmd ∧
    Block.LiteralSpan domain r z (v 13) 0 cmd.literals (literalSource v f) tag ∧
    Block.LoopRegs u b (v 10) (v 14-n-cmd.length) (cmd.next q) ∧
    let final := advancedRAM v u r z f tag cmd
    AdvancedSlots v u (frameRAM v a) final n cmd ∧ OutputCommand v final data tag cmd ∧
    Link.AtPC text domain s k (if q.count-1 = 0 then ZstdPC.block+1480 else ZstdPC.block+958) b final

theorem DirectCopied.advance (res : DirectCopied domain v m n q cmd f tag data s)
    (h : DirectEntry domain v) (above : v 2 ≤ v 13) :
    DirectAdvanced domain v m n q cmd f tag data s := by
  obtain ⟨w,u,t,a,r,z,k,b,ctx,region,ok,regs,mem,span,keep,dst,len,bytes,hit⟩ := res
  have slots := ctx.matchSlots h above ok regs mem span
  obtain ⟨updated,output⟩ := ctx.advanced h above ok slots bytes
  have out := (keep 8 (by decide) rfl (by decide)).trans regs.out
  have stk := (keep 2 (by decide) rfl (by decide)).trans regs.stack
  have := ctx.input.top
  have := ctx.call.output
  have := ctx.call.sp
  have := h.innerTop
  have := h.top
  have := h.fits 2
  have := h.small
  have := ok.fit
  have := ok.literal
  have := ok.matchLen
  obtain ⟨j,left,room,limit,same,done⟩ :=
    Block.zstdAdvance hit (dst.trans out.symm) len
      ((keep 26 (by decide) rfl (by decide)).trans regs.count)
      ((keep 27 (by decide) rfl (by decide)).trans regs.space)
      ((keep 21 (by decide) rfl (by decide)).trans regs.matchLen) (by omega)
      (fun i lo hi => h.mapped i (by omega) (by omega))
      (pos := 0) (by rw [out]; exact slots.position)
      (fun i lo hi => h.mapped i (by omega) (by omega)) (by rw [out]; exact slots.callback)
      (by omega) (by omega) (fun i lo hi => ctx.input.mapped i (by omega) (by omega))
      (left := cmd.left) (by rw [stk]; exact slots.leftBits) (by omega) ok.matchLen (by omega)
  rw [out,Nat.zero_add] at done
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
  refine ⟨w,u,t,a,r,z,_,j,ctx,region,ok,regs,mem,span,?_,updated,output,done⟩
  exact ⟨fixed,(held 18 (by decide) rfl (by decide)).trans regs.frame,
    (held 8 (by decide) rfl (by decide)).trans regs.out,
    (held 9 (by decide) rfl (by decide)).trans regs.base,
    (held 26 (by decide) rfl (by decide)).trans regs.count,room,left,limit,
    (held 20 (by decide) rfl (by decide)).trans regs.page,
    (held 25 (by decide) rfl (by decide)).trans regs.width⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
