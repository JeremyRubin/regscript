import Zstd.Huffman.QueueMemory

/-! One call may consume several streams, returning a new descriptor
    for the next request. A failed read can leave partial output. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

open Zstd.LiteralSource

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a : RAM}
  {ptr idx width frame work lo hi dst n base left next fuel : Nat}
  {tree : Zstd.Huffman} {ss rest : List Segment} {seg : Segment}
  {input old output : ByteArray}

def Run (domain : Nat → Prop) (s : Cpu) (u : Registers) (m : RAM)
    (work lo hi : Nat) (tree : Zstd.Huffman) (width : Nat) (old : ByteArray)
    (result : Option (ByteArray × List Segment)) : Prop :=
  ∃ k v a, PartKept u v ∧ Untouched (u 9) (u 10) (u 8) m a ∧
    Link.AtPC Verifier.text domain s k (ZstdPC.emit+360) v a ∧
    match result with
    | none => v 20 = 0
    | some (out,rest) => v 20 = 1 ∧ Appended old out a (u 10) (u 8) ∧
        ∃ j, Queue domain a (u 9) (u 18) work lo hi tree j width rest

def Runs : Prop :=
  ∀ {domain : Nat → Prop} {s : Cpu} {u : Registers} {m : RAM}
    {work lo hi idx width fuel : Nat} {tree : Zstd.Huffman} {ss : List Segment}
    (old : ByteArray),
    Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+249) u m →
    Queue domain m (u 9) (u 18) work lo hi tree idx width ss →
    Targets domain (u 9) (u 18) work lo hi (u 10) (u 8) →
    u 17 = quota ss → 0 < u 8 → u 8 ≤ remaining ss →
    u 11 = 63 → u 12 = 64 → u 13 = 4096 → u 14 = 8 →
    Run domain s u m work lo hi tree width old (copy old (u 8) ss)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
