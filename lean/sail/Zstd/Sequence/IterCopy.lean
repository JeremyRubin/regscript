import Zstd.Sequence.IterCopyBytes

/-! Execute a resident sequence at an arbitrary output position.
    The literal cursor advances only for raw input, while a match
    may refer to any byte already in the output. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {domain : Nat → Prop} {s : Cpu} {v w u t r b : Registers} {m a z : RAM}
  {q : SequenceStart} {cmd : CommandView} {f : RunForm}
  {n pos src tag used room fuel : Nat} {data tail : List Byte}

theorem DirectFirst.iterSpan (ctx : DirectFirst domain v m w u t a)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ tail)))
    (plain : tag ≤ 1) (fits : n < f.capacity)
    (payload : data.length = if tag = 0 then n else 1)
    (space : ResidentBuffers v) (usedLe : used ≤ n) (capacity : pos+(n-used)+room ≤ v 14)
    (lit : cmd.literals ≤ n-used)
    (regs : Block.CopyRegs u r (v 10) room (n-used) (q.count-1) cmd pos)
    (mem : RestartSlots domain v u (frameRAM v a) z (cmd.next q) cmd.history
      (literalSource v f + if tag = 0 then used else 0) tag (n-used) pos) :
    Block.LiteralSpan domain r z (v 13) pos cmd.literals
      (literalSource v f + if tag = 0 then used else 0) tag := by
  obtain ⟨_,width,endPtr,_⟩ := ctx.payload h plain fits
  let ptr := literalSource v f + if tag = 0 then used else 0
  have start : u 11 ≤ ptr := by unfold ptr; rw [← width]; omega
  have bound : ptr+(if tag = 0 then cmd.literals else 1) ≤ u 11+u 12 := by
    unfold ptr
    split at payload <;> rename_i raw
    · simp only [if_pos raw]; omega
    simp only [if_neg raw]; omega
  have := space.endPtr
  have := h.outputAbove
  have := h.small
  have := h.fits 2
  have := h.dataAbove
  have := ctx.body
  have := ctx.input.top
  have := ctx.input.range
  have := ctx.call.sp
  have := h.innerTop
  have := h.top
  have := regs.stack
  have := mem.out.fits
  have := regs.direct
  have out := regs.out
  have mapped := ctx.input.mapped
  change Block.LiteralSpan domain r z (v 13) pos cmd.literals ptr tag
  refine ⟨⟨regs.position,regs.literal,by omega,by omega,by omega,?_,?_,
      by omega,by omega,?_⟩,?_,by omega,by omega,by omega,
      plain,?_,?_,by omega,?_,by omega,?_,?_,?_,?_⟩
  · exact fun i lo hi => mem.out.mapped i (by omega) (by omega)
  · rw [regs.direct,Nat.add_zero,out,mem.out.base]
  · exact fun i lo hi => mapped i (by omega) (by omega)
  · exact fun i lo hi => mapped i (by omega) (by omega)
  · rw [regs.stack]; exact mem.kind
  · rw [regs.stack]; exact mem.ptr
  · exact fun i lo hi => ctx.input.source i (by omega) (by omega)
  · exact fun i lo hi => h.buffer i (by omega) (by omega)
  · intro raw
    have := space.apart h payload raw
    unfold ptr
    rw [if_pos raw]
    omega
  · rw [regs.available]; exact lit
  rw [regs.available]; omega

private theorem iterMatchInput {body : List Byte} (h : LiteralEntry domain v m body)
    (space : ResidentBuffers v) (capacity : pos+(n-used)+room ≤ v 14)
    (lit : cmd.literals ≤ n-used) (minimum : 3 ≤ cmd.length) (len : cmd.length ≤ room)
    (dist : 0 < cmd.distance) (backed : cmd.distance ≤ pos+cmd.literals)
    (regs : Block.CopyRegs u r (v 10) room (n-used) (q.count-1) cmd pos)
    (span : Block.LiteralSpan domain r z (v 13) pos cmd.literals src tag)
    (above : r 2+112 ≤ v 13) (keep : Block.LiteralKept r b) (dst : b 12 = v 13+pos) :
    Block.CopyMatch.Input domain b (v 13+pos+cmd.literals) cmd.distance cmd.length := by
  have stk := keep 2 (by decide) (by decide) rfl
  have cnt := (keep 22 (by decide) (by decide) rfl).trans regs.literal
  have := span.stackEnd
  have := h.small
  have := space.endPtr
  refine ⟨by omega,fun i lo hi => span.frame i (by omega) (by omega),by rw [dst,cnt],
    (keep 23 (by decide) (by decide) rfl).trans regs.distance,
    (keep 21 (by decide) (by decide) rfl).trans regs.matchLen,dist,by omega,
    by omega,by omega,by omega,?_,by omega,?_,by omega⟩
  · rw [keep 8 (by decide) (by decide) rfl]
    exact Nat.lt_of_le_of_lt (Nat.le_add_right ..) span.out
  exact fun i lo hi => h.buffer i (by omega) (by omega)

def Block.IterCopied (domain : Nat → Prop) (v u r : Registers) (z : RAM)
    (pos src tag : Nat) (cmd : CommandView) (s : Cpu) : Prop :=
  ∃ k b, Block.LiteralSpan domain r z (v 13) pos cmd.literals src tag ∧
    Block.CopyMatch.Held r b ∧ b 10 = u 13 ∧ b 11 = cmd.size ∧
    Block.IterOutput v r z pos src tag cmd ∧
    Link.AtPC text domain s k (ZstdPC.block+952) b (Block.iterRAM v r z pos src tag cmd)

theorem DirectFirst.iterCopy (ctx : DirectFirst domain v m w u t a)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ tail)))
    (plain : tag ≤ 1) (fits : n < f.capacity)
    (payload : data.length = if tag = 0 then n else 1)
    (space : ResidentBuffers v) (usedLe : used ≤ n) (capacity : pos+(n-used)+room ≤ v 14)
    (lit : cmd.literals ≤ n-used) (minimum : 3 ≤ cmd.length) (len : cmd.length ≤ room)
    (dist : 0 < cmd.distance) (backed : cmd.distance ≤ pos+cmd.literals)
    (regs : Block.CopyRegs u r (v 10) room (n-used) (q.count-1) cmd pos)
    (mem : RestartSlots domain v u (frameRAM v a) z (cmd.next q) cmd.history
      (literalSource v f + if tag = 0 then used else 0) tag (n-used) pos)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1214) r z) :
    Link.ThroughMemory text domain (Block.IterCopied domain v u r z pos
      (literalSource v f + if tag = 0 then used else 0) tag cmd) s := by
  have span := ctx.iterSpan h plain fits payload space usedLe capacity lit regs mem
  have above : r 2+112 ≤ v 13 := by
    have := h.outputAbove
    have := ctx.input.top
    have := ctx.call.sp
    have := h.innerTop
    have := h.top
    have := regs.stack
    omega
  apply (span.run hit).bind
  rintro back ⟨j,d,keep,dst,go⟩
  have inputs := iterMatchInput (q := q) h space capacity lit minimum len dist backed
    regs span above keep dst
  have run := Block.zstdCopyMatch go inputs (by
    rw [keep 2 (by decide) (by decide) rfl,keep 22 (by decide) (by decide) rfl,regs.literal]
    exact span.high)
  rw [keep 2 (by decide) (by decide) rfl] at run
  apply run.map
  rintro ret ⟨k,b,held,out,size,done⟩
  rw [keep 8 (by decide) (by decide) rfl,regs.out] at out
  rw [keep 22 (by decide) (by decide) rfl,regs.literal,inputs.len] at size
  refine ⟨k,b,span,?_,out,size,Block.iterRAM.output span above dist backed,done⟩
  intro i link quiet free
  rw [held i link quiet free,keep i link (by simp at free; omega) quiet]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
