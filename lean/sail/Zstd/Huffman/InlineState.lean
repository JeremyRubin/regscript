import Zstd.Huffman.IterRuns

/-! The inlined loop keeps the literal descriptor at sp+96. Project
    its live arguments to the common cursor and output contracts. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit.Inline

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v r w : Registers} {m a : RAM} {s : Cpu}
  {ptr idx total segment available left n fuel : Nat}
  {work log base next : Nat} {lookup : Nat → Option Zstd.Code}
  {input old output : ByteArray}

def view (u : Registers) : Registers :=
  fun i => match i with
  | 8 => u 10
  | 9 => u 2+96
  | 10 => u 11
  | 17 => u 15
  | _ => u i

structure PartDone (u v : Registers) (m a : RAM) (old output : ByteArray)
    (idx total segment available left n next : Nat) : Prop where
  kept : Block.IterHeld u v
  target : v 12 = readLE m 8 (u 2+24)
  request : v 10 = u 10-n
  dst : v 11 = u 11+n
  avail : v 15 = nextAvailable (total-n) segment (available-n)
  index : readLE a 4 (u 2+96+80) = if available-n = 0 then idx+1 else idx
  count : readLE a 4 (u 2+96+12) = total-n
  length : readLE a 4 (u 2+96+84) = segment
  capacity : readLE a 4 (u 2+96+88) = nextAvailable (total-n) segment (available-n)
  residual : readLE a 4 (u 2+96+16 * idx+24) = next
  bounded : next ≤ left
  appended : Appended old output a (u 11) n
  outside : PartOutside (view u) m a idx n

def PartResult (domain : Nat → Prop) (u : Registers) (m : RAM) (s : Cpu)
    (old : ByteArray) (idx total segment available left : Nat)
    (out : Option (Nat × ByteArray)) : Prop :=
  let n := min (u 10) available
  match out with
  | none => ∃ k v a, Block.IterHeld u v ∧ PartOutside (view u) m a idx n ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.block+502) v a
  | some (next,output) => ∃ k v a, PartDone u v m a old output idx total segment available left n next ∧
      Link.AtPC Verifier.text domain s k (if u 10 = n then ZstdPC.block+1368 else ZstdPC.block+1253) v a

def Parts : Prop :=
  ∀ {domain : Nat → Prop} {u : Registers} {m : RAM} {s : Cpu}
    {idx total segment available left fuel work log base : Nat}
    {lookup : Nat → Option Zstd.Code} {input : ByteArray} (old : ByteArray),
    Link.AtPC Verifier.text domain s fuel (ZstdPC.block+1253) u m →
    CodeTable domain m (u 18) work lookup log →
    Cursor domain m (u 2+96) idx total segment available left →
    PartSpace domain (view u) m work base input idx left (min (u 10) available) →
    u 2+96+92 ≤ u 11 → Mapped domain 8 (u 2+24) →
    u 15 = available → 0 < available → 0 < u 10 → u 10 < 2^31 →
    u 25 = 64 → u 20 = 4096 →
    PartResult domain u m s old idx total segment available left
      (partRead lookup log input left old (u 10) available)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit.Inline
