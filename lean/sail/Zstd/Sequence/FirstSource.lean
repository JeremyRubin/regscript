import Zstd.Sequence.CopyState
import Zstd.Sequence.LiteralSpan

/-! Locate the payload bytes again at the first direct copy. For a
    raw run the pending copy must have disjoint source and destination.
    A repeated run reads its byte before calling memset. -/
namespace RegScript.RV64.SailProof.ZstdOp

open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {domain : Nat → Prop} {v u w t r : Registers} {m a z : RAM} {cmd : CommandView}
  {q : SequenceStart} {f : RunForm} {n tag : Nat} {data tail : List Byte}

def literalSource (v : Registers) (f : RunForm) :=
  v 11+(sizeField (v 14)).length+f.width

theorem DirectFirst.payload (ctx : DirectFirst domain v m w u t a)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ tail)))
    (plain : tag ≤ 1) (fits : n < f.capacity) :
    Block.kind (Block.byte u (frameRAM v a)) = tag ∧
    u 11+Block.width u (frameRAM v a) = literalSource v f ∧
    literalSource v f+data.length ≤ u 11+u 12 ∧
    ∀ i b, data[i]? = some b → (frameRAM v a (literalSource v f + i)).toNat = b.toNat := by
  let body := f.header tag n ++ (data ++ tail)
  have len : u 12 = body.length := by
    have endPtr := ctx.endPtr
    rw [ctx.body,h.source.length,List.length_append] at endPtr
    unfold body
    omega
  have bytes (i : Nat) (b : Byte) (get : body[i]? = some b) :
      (frameRAM v a (u 11 + i)).toNat = b.toNat := by
    have hi : i < u 12 := by rw [len]; exact (List.getElem?_eq_some_iff.mp get).choose
    rw [ctx.source i hi,ctx.body,Nat.add_assoc]
    apply h.source.bytes
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    exact get
  obtain ⟨kind,width,_⟩ := Block.headerAt plain fits bytes
  refine ⟨kind,by rw [width,ctx.body,literalSource],?_,?_⟩
  · rw [literalSource,ctx.body,len]
    simp only [body,List.length_append,RunForm.headerLength]
    omega
  intro i b get
  have dup : body[(f.header tag n).length + i]? = some b := by
    have hi := (List.getElem?_eq_some_iff.mp get).choose
    unfold body
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left hi,get]
  have found := bytes _ _ dup
  rw [ctx.body,RunForm.headerLength,← Nat.add_assoc] at found
  exact found

theorem DirectFirst.literalSpan (ctx : DirectFirst domain v m w u t a)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ tail)))
    (plain : tag ≤ 1) (fits : n < f.capacity)
    (payload : data.length = if tag = 0 then n else 1)
    (apart : tag = 0 → v 13+cmd.literals ≤ literalSource v f ∨
      literalSource v f+cmd.literals ≤ v 13)
    (valid : Block.CopyBounds n (v 14) cmd)
    (regs : Block.CopyRegs u r (v 10) (v 14-n) n (q.count-1) cmd)
    (mem : Block.CopySlots domain v u (frameRAM v a) z q n cmd) :
    Block.LiteralSpan domain r z (v 13) 0 cmd.literals (literalSource v f) tag ∧
    ∀ i b, data[i]? = some b → (z (literalSource v f + i)).toNat = b.toNat := by
  obtain ⟨kind,src,bound,bytes⟩ := ctx.payload h plain fits
  have start : u 11 ≤ literalSource v f := by rw [← src]; omega
  have short : (if tag = 0 then cmd.literals else 1) ≤ data.length := by
    have := valid.literal
    rw [payload]
    split <;> omega
  have := valid.fit
  have := valid.literal
  have := h.outputAbove
  have := h.outputFits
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
  constructor
  · refine ⟨⟨regs.position,regs.literal,by decide,by omega,by omega,?_,?_,
      by rw [Nat.add_zero]; exact h.fits 13,by omega,?_⟩,?_,by omega,by omega,by omega,
      plain,?_,?_,by omega,?_,by omega,?_,?_,?_,?_⟩
    · exact fun i lo hi => mem.out.mapped i (by omega) (by omega)
    · rw [regs.direct,Nat.add_zero,out,mem.out.base]
    · exact fun i lo hi => mapped i (by omega) (by omega)
    · exact fun i lo hi => mapped i (by omega) (by omega)
    · rw [regs.stack,mem.tag,kind]
    · rw [regs.stack,mem.source,src]
    · exact fun i lo hi => ctx.input.source i (by omega) (by omega)
    · exact fun i lo hi => h.buffer i (by omega) (by omega)
    · simpa only [Nat.add_zero] using apart
    · rw [regs.available]; exact valid.literal
    rw [regs.available]; omega
  intro i b get
  have hi := (List.getElem?_eq_some_iff.mp get).choose
  have eq := mem.input (literalSource v f + i-u 11) (by omega)
  rw [Nat.add_sub_of_le (by omega)] at eq
  rw [eq]
  exact bytes i b get

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
