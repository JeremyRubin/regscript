import Zstd.Sequence.FirstSource
import Zstd.Sequence.LiteralRun
import Zstd.Sequence.LiteralBytes
import Zstd.Sequence.CopyMatchState

/-! The first sequence can only use a source in its own literal run.
    This provides the initialized prefix required by the overlap copy. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {domain : Nat → Prop} {s : Cpu} {v u r t : Registers} {m z : RAM} {cmd : CommandView}
  {q : SequenceStart} {f : RunForm} {n tag : Nat} {data tail : List Byte}

def firstRAM (v r : Registers) (z : RAM) (f : RunForm) (tag : Nat) (cmd : CommandView) :=
  Block.literalRAM r z (v 13) (literalSource v f) cmd.literals tag

def OutputLiterals (v : Registers) (a : RAM) (data : List Byte) (tag count : Nat) : Prop :=
  ∀ i, i < count → ∃ b, data[if tag = 0 then i else 0]? = some b ∧
    (a (v 13 + i)).toNat = b.toNat

def MatchStart (domain : Nat → Prop) (v r : Registers) (z : RAM)
    (f : RunForm) (tag : Nat) (data : List Byte) (cmd : CommandView) (s : Cpu) : Prop :=
  let a := firstRAM v r z f tag cmd
  ∃ k t, Block.LiteralKept r t ∧
    Block.CopyMatch.Input domain t (v 13+cmd.literals) cmd.distance cmd.length ∧
    readLE a 8 (t 2+32) = t 22 * 2^32 ∧ OutputLiterals v a data tag cmd.literals ∧
    Link.AtPC text domain s k (ZstdPC.block+1368) t a

theorem matchInput {a : RAM} {body : List Byte} (h : LiteralEntry domain v m body)
    (endPtr : v 13+v 14 < 2^64) (valid : Block.CopyBounds n (v 14) cmd)
    (regs : Block.CopyRegs u r (v 10) (v 14-n) n (q.count-1) cmd)
    (span : Block.LiteralSpan domain r a (v 13) 0 cmd.literals (literalSource v f) tag)
    (keep : Block.LiteralKept r t) (dst : t 12 = v 13) :
    Block.CopyMatch.Input domain t (v 13+cmd.literals) cmd.distance cmd.length := by
  have stk := keep 2 (by decide) (by decide) rfl
  have cnt := (keep 22 (by decide) (by decide) rfl).trans regs.literal
  have := span.target
  have := span.stackEnd
  have := valid.distance
  have := valid.backed
  have := valid.fit
  have := valid.literal
  have := valid.minimum
  have := valid.matchLen
  have := h.small
  refine ⟨by omega,fun i lo hi => span.frame i (by omega) (by omega),by rw [dst,cnt],
    (keep 23 (by decide) (by decide) rfl).trans regs.distance,
    (keep 21 (by decide) (by decide) rfl).trans regs.matchLen,valid.distance,by omega,
    by omega,by omega,by omega,?_,by omega,?_,by omega⟩
  · rw [keep 8 (by decide) (by decide) rfl]
    exact Nat.lt_of_le_of_lt (Nat.le_add_right ..) span.out
  exact fun i lo hi => h.buffer i (by omega) (by omega)

def DirectMatch (domain : Nat → Prop) (v : Registers) (m : RAM) (n : Nat)
    (q : SequenceStart) (cmd : CommandView) (f : RunForm) (tag : Nat)
    (data : List Byte) (s : Cpu) : Prop :=
  ∃ w u t a r z, DirectFirst domain v m w u t a ∧
    Block.Region domain u (frameRAM v a) (v 10) ∧
    Block.CopyBounds n (v 14) cmd ∧
    Block.CopyRegs u r (v 10) (v 14-n) n (q.count-1) cmd ∧
    Block.CopySlots domain v u (frameRAM v a) z q n cmd ∧
    Block.LiteralSpan domain r z (v 13) 0 cmd.literals (literalSource v f) tag ∧
    MatchStart domain v r z f tag data cmd s

theorem DirectCopy.literals (res : DirectCopy domain v m n q cmd s)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ tail)))
    (plain : tag ≤ 1) (fits : n < f.capacity)
    (payload : data.length = if tag = 0 then n else 1)
    (endPtr : v 13+v 14 < 2^64)
    (apart : tag = 0 → v 13+cmd.literals ≤ literalSource v f ∨
      literalSource v f+cmd.literals ≤ v 13) :
    Link.ThroughMemory text domain (DirectMatch domain v m n q cmd f tag data) s := by
  obtain ⟨w,u,t,a,k,r,z,ctx,region,_,valid,regs,mem,hit⟩ := res
  obtain ⟨span,bytes⟩ := ctx.literalSpan h plain fits payload apart valid regs mem
  apply (span.run hit).map
  rintro back ⟨j,b,keep,ptr,done⟩
  have inputs := matchInput (q := q) h endPtr valid regs span keep ptr
  refine ⟨w,u,t,a,r,z,ctx,region,valid,regs,mem,span,j,b,keep,inputs,?_,?_,done⟩
  · rw [keep 2 (by decide) (by decide) rfl,keep 22 (by decide) (by decide) rfl,regs.literal]
    exact span.high
  intro i hi
  have := valid.literal
  have bound : (if tag = 0 then i else 0) < data.length := by
    rw [payload]
    split <;> omega
  have get := List.getElem?_eq_getElem bound
  refine ⟨_,get,?_⟩
  have copied := span.read i hi
  rw [Nat.add_zero] at copied
  rw [firstRAM,copied]
  exact bytes _ _ get

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
