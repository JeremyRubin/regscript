import Zstd.Sequence.CopyMatch
import Zstd.Sequence.MatchBytes

/-! Combine the raw or repeated literals with the selected match.
    At the next instruction the output bytes are present, and the
    advance arguments give the entire command length. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM} {cmd : CommandView}
  {q : SequenceStart} {f : RunForm} {n tag : Nat} {data : List Byte}

def DirectCopied (domain : Nat → Prop) (v : Registers) (m : RAM) (n : Nat)
    (q : SequenceStart) (cmd : CommandView) (f : RunForm) (tag : Nat)
    (data : List Byte) (s : Cpu) : Prop :=
  ∃ w u t a r z k b, DirectFirst domain v m w u t a ∧
    Block.Region domain u (frameRAM v a) (v 10) ∧
    Block.CopyBounds n (v 14) cmd ∧
    Block.CopyRegs u r (v 10) (v 14-n) n (q.count-1) cmd ∧
    Block.CopySlots domain v u (frameRAM v a) z q n cmd ∧
    Block.LiteralSpan domain r z (v 13) 0 cmd.literals (literalSource v f) tag ∧
    Block.CopyMatch.Held r b ∧ b 10 = u 13 ∧ b 11 = cmd.literals+cmd.length ∧
    OutputCommand v (matchRAM v r z f tag cmd) data tag cmd ∧
    Link.AtPC text domain s k (ZstdPC.block+952) b (matchRAM v r z f tag cmd)

theorem DirectMatch.copy (res : DirectMatch domain v m n q cmd f tag data s) :
    Link.ThroughMemory text domain (DirectCopied domain v m n q cmd f tag data) s := by
  obtain ⟨w,u,t,a,r,z,ctx,region,valid,regs,mem,span,k,b,keep,inputs,high,bytes,hit⟩ := res
  have run := Block.zstdCopyMatch hit inputs high
  rw [keep 2 (by decide) (by decide) rfl] at run
  apply run.map
  rintro back ⟨j,l,held,dst,size,done⟩
  rw [keep 8 (by decide) (by decide) rfl,regs.out] at dst
  rw [keep 22 (by decide) (by decide) rfl,regs.literal,inputs.len] at size
  refine ⟨w,u,t,a,r,z,j,l,ctx,region,valid,regs,mem,span,?_,dst,size,
    matchRAM.output span valid bytes,done⟩
  intro i link quiet free
  rw [held i link quiet free,keep i link (by simp at free; omega) quiet]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
