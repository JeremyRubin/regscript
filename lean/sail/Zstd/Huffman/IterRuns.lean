import Zstd.Huffman.QueueMemory

/-! The inlined literal reader returns the original destination from
    the dispatch spill. A failed request can have written a prefix. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier Emit Zstd.LiteralSource

noncomputable section

def IterHeld (u t : Registers) :=
  ∀ i, i ∉ [5,6,7,10,11,12,13,14,15,16,17,19,24,28,29,30,31] → t i = u i

def IterRun (domain : Nat → Prop) (s : Cpu) (u : Registers) (m : RAM)
    (work lo hi dst : Nat) (tree : Zstd.Huffman) (width : Nat) (old : ByteArray)
    (result : Option (ByteArray × List Segment)) : Prop :=
  ∃ k t a, IterHeld u t ∧ Emit.Untouched (u 2+96) dst (u 22) m a ∧
    match result with
    | none => Link.AtPC text domain s k (ZstdPC.block+502) t a
    | some (output,rest) => t 12 = dst ∧ Appended old output a dst (u 22) ∧
        (∃ j, Queue domain a (u 2+96) (u 18) work lo hi tree j width rest) ∧
        Link.AtPC text domain s k (ZstdPC.block+1368) t a

def IterRuns : Prop :=
  ∀ {domain : Nat → Prop} {s : Cpu} {u : Registers} {m : RAM}
    {work lo hi dst idx width fuel : Nat} {tree : Zstd.Huffman} {ss : List Segment}
    (old : ByteArray),
    Link.AtPC text domain s fuel (ZstdPC.block+1244) u m →
    Queue domain m (u 2+96) (u 18) work lo hi tree idx width ss →
    Targets domain (u 2+96) (u 18) work lo hi dst (u 22) →
    Mapped domain 8 (u 2+24) → readLE m 8 (u 2+24) = dst →
    0 < u 22 → u 22 ≤ remaining ss → u 20 = 4096 → u 25 = 64 →
    IterRun domain s u m work lo hi dst tree width old (copy old (u 22) ss)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
