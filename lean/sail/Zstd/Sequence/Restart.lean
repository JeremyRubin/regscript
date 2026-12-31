import Zstd.Sequence.RestartSlots

/-! Recover the live decoder state after the first direct command,
    before either another command or the terminal literal run. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {domain : Nat → Prop} {s : Cpu} {v u w t r : Registers} {m a z : RAM}
  {q : SequenceStart} {cmd : CommandView} {f : RunForm} {n tag : Nat} {data : List Byte}

private theorem DirectFirst.restartKept (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (workAbove : v 2 ≤ v 10) (inputAbove : v 2 ≤ v 11)
    (outputAbove : v 2 ≤ v 13) (inputSep : v 13+v 14 ≤ v 11 ∨ v 11+v 12 ≤ v 13)
    (workSep : v 13+v 14 ≤ v 10 ∨ v 10+5120 ≤ v 13)
    (ok : Block.CopyBounds n (v 14) cmd)
    (regs : Block.CopyRegs u r (v 10) (v 14-n) n (q.count-1) cmd)
    (span : Block.LiteralSpan domain r z (v 13) 0 cmd.literals (literalSource v f) tag) :
    Block.RestartKept v u z (advancedRAM v u r z f tag cmd) := by
  have := ctx.input.top
  have := ctx.call.sp
  have := ctx.call.state
  have := ctx.call.output
  have := ctx.body
  have := ctx.endPtr
  have := regs.stack
  have := h.innerTop
  have := h.top
  have := ok.literal
  have := ok.fit
  have := ok.matchLen
  have unchanged (i : Nat) (skip : i < u 13+8 ∨ u 13+12 ≤ i)
      (spill : i < Block.sp u+8 ∨ Block.sp u+16 ≤ i)
      (dispatch : i < Block.sp u+24 ∨ Block.sp u+40 ≤ i)
      (ptr : i < Block.sp u+96 ∨ Block.sp u+104 ≤ i)
      (count : i < Block.sp u+108 ∨ Block.sp u+112 ≤ i)
      (out : i < v 13 ∨ v 13+v 14 ≤ i) :
      advancedRAM v u r z f tag cmd i = z i := by
    rw [advancedRAM,store_outside _ _ _ _ _ skip,
      matchRAM.keep _ _ _ _ _ ok.distance i (by omega) (by omega)]
    exact span.outside i (by omega) (by omega) (by omega) (by omega) (by omega)
  constructor <;> intros <;> apply unchanged <;> omega

theorem DirectFirst.restartSlots (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (workAbove : v 2 ≤ v 10) (inputAbove : v 2 ≤ v 11)
    (outputAbove : v 2 ≤ v 13) (inputSep : v 13+v 14 ≤ v 11 ∨ v 11+v 12 ≤ v 13)
    (workSep : v 13+v 14 ≤ v 10 ∨ v 10+5120 ≤ v 13)
    (region : Block.Region domain u (frameRAM v a) (v 10))
    (ok : Block.CopyBounds n (v 14) cmd)
    (regs : Block.CopyRegs u r (v 10) (v 14-n) n (q.count-1) cmd)
    (mem : Block.CopySlots domain v u (frameRAM v a) z q n cmd)
    (span : Block.LiteralSpan domain r z (v 13) 0 cmd.literals (literalSource v f) tag)
    (advanced : AdvancedSlots v u (frameRAM v a) (advancedRAM v u r z f tag cmd) n cmd) :
    RestartSlots domain v u (frameRAM v a) (advancedRAM v u r z f tag cmd) (cmd.next q)
      cmd.history (literalSource v f + if tag = 0 then cmd.literals else 0) tag
      (n-cmd.literals) cmd.size := by
  have keep := ctx.restartKept h workAbove inputAbove outputAbove inputSep workSep ok regs span
  have := ctx.input.top
  have := ctx.call.sp
  have := ctx.call.output
  have := h.innerTop
  have := h.top
  have := h.fits 2
  have out : LoopOutput domain v u (advancedRAM v u r z f tag cmd) cmd.size := by
    refine ⟨by omega,fun i lo hi => h.mapped i (by omega) (by omega),
      (read_same _ _ ?_).trans mem.out.base,advanced.position,(read_same _ _ ?_).trans mem.out.size,
      (read_same _ _ ?_).trans mem.out.tape,(read_same _ _ ?_).trans mem.out.callback⟩
    all_goals exact fun i lo hi => keep.out i (by omega) (by omega) (by omega)
  have kind := span.kind
  rw [regs.stack] at kind
  refine ⟨advanced.saved,out,keep.state mem.state,keep.history mem.history,
    (read_same _ _ ?_).trans mem.left,?_,(read_same _ _ ?_).trans kind,advanced.remaining,
    fun i hi => (keep.input _ (by omega) (by omega)).trans (mem.input i hi),⟨mem.rom.mapped,?_⟩⟩
  · exact fun i lo hi => keep.stack i (by omega) (by omega) (by omega) (by omega) (by omega)
  · have ptr := span.pointer
    rw [regs.stack,Nat.add_zero] at ptr
    refine (read_same _ _ ?_).trans ptr
    intro i lo hi
    have := regs.stack
    rw [advancedRAM,store_outside _ _ _ _ _ (by omega)]
    exact matchRAM.keep _ _ _ _ _ ok.distance i (by omega) (by omega)
  · exact fun i lo hi => keep.stack i (by omega) (by omega) (by omega) (by omega) (by omega)
  intro i hi
  have := region.below
  have := region.room
  rw [keep.below _ (by omega)]
  exact mem.rom.bytes i hi

theorem DirectAdvanced.restart (res : DirectAdvanced domain v m n q cmd f tag data s)
    (h : DirectEntry domain v) (workAbove : v 2 ≤ v 10) (inputAbove : v 2 ≤ v 11)
    (outputAbove : v 2 ≤ v 13) (inputSep : v 13+v 14 ≤ v 11 ∨ v 11+v 12 ≤ v 13)
    (workSep : v 13+v 14 ≤ v 10 ∨ v 10+5120 ≤ v 13) (more : 1 < q.count) :
    ∃ w u t a k b final, DirectFirst domain v m w u t a ∧
      Block.Region domain u (frameRAM v a) (v 10) ∧
      Block.CopyBounds n (v 14) cmd ∧
      Block.LoopRegs u b (v 10) (v 14-n-cmd.length) (cmd.next q) ∧
      RestartSlots domain v u (frameRAM v a) final (cmd.next q) cmd.history
        (literalSource v f + if tag = 0 then cmd.literals else 0) tag (n-cmd.literals) cmd.size ∧
      OutputCommand v final data tag cmd ∧ Link.AtPC text domain s k (ZstdPC.block+958) b final := by
  obtain ⟨w,u,t,a,r,z,k,b,ctx,region,ok,regs,mem,span,loop,advanced,output,done⟩ := res
  have rs := ctx.restartSlots h workAbove inputAbove outputAbove inputSep workSep
    region ok regs mem span advanced
  rw [if_neg (by omega)] at done
  exact ⟨w,u,t,a,k,b,_,ctx,region,ok,loop,rs,output,done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
