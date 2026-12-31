import Zstd.Paged.CodedSetup
import Zstd.Huffman.FseList
import Zstd.Huffman.Weights
import Zstd.Huffman.FseReadInput

/-! The weight section starts with one byte. For the FSE
    representation only the bounded table-and-marker read needs
    the wire bridge. The alternating decoder runs here. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Coded

open Verifier Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u t r v j : Registers} {m a z : RAM}
  {fuel work pc : Nat} {tree : Zstd.Huffman}


def start (input : ByteArray) : Option (Zstd.Table × ByteArray × Nat) := do
  let (table,rest) ← Zstd.wireReadFse Zstd.bitRead input 6 12
  let left ← Zstd.startBits rest
  guard (2*table.log ≤ left)
  return (table,rest,left)

def Started (domain : Nat → Prop) (u r : Registers) (a : RAM)
    (decoded : Option (Zstd.Table × ByteArray × Nat)) (s : Cpu) : Prop :=
  ∃ k v b, WeightKept u r a v b ∧
    match decoded with
    | none => Link.AtPC text domain s k (ZstdPC.block+502) v b
    | some (table,rest,left) =>
      WeightTable u r a b table rest ∧ Weights.Valid table ∧
      Zstd.startBits rest = some left ∧ 2*table.log ≤ left ∧
      v 10 = r 22+r 21-rest.size ∧ v 13 = left ∧ v 14 = 2*table.log ∧
      v 16 = table.log ∧ v 12 = left%8 ∧
      Link.AtPC text domain s k (ZstdPC.block+519) v b

def ReadWeights :=
  ∀ {domain : Nat → Prop} {u r : Registers} {a : RAM} {s : Cpu} {fuel : Nat},
    Link.AtPC text domain s fuel (ZstdPC.block+86) r a → Input domain u → Fixed u r →
    320 ≤ sp u → Mapped domain 320 (sp u-320) → u 2 ≤ u 11 →
    u 11 ≤ r 22 → r 22+r 21 ≤ u 11+u 12 → r 21 < 128 →
    Link.ThroughFills text domain (Started domain u r a (start (weightInput r a))) s

def weightLoop (p : Zstd.Table × ByteArray × Nat) :=
  let (table,rest,left) := p
  Zstd.weightsLoop Zstd.bitRead rest table (left-2*table.log)
    (Zstd.bitRead rest (left-table.log) table.log)
    (Zstd.bitRead rest (left-2*table.log) table.log) 254

def span (b : Nat) := if b < 128 then b else (b-127+1)/2

def weights (m : RAM) (p n : Nat) : Option (List Nat) :=
  let b := readLE m 1 p
  if n = 0 then none
  else if n-1 < span b then none
  else if b < 128 then (start (bytes m (p+1) b)).bind weightLoop
  else some ((List.range (b-127)).map (Nibbles.weight m (p+1)))

def Loaded (domain : Nat → Prop) (u : Registers) (m : RAM) (work pc : Nat) (t : Registers)
    (n : Nat) (result : Option (List Nat)) (s : Cpu) :=
  match result with
  | none => Rejected domain u m work pc s
  | some ws => ∃ j z, WeightList domain u t j (codedRAM u m) z ws n work ∧
      Histogram.Result text domain s ZstdPC.block j z ws

def Before (u : Registers) (m z : RAM) :=
  ∀ i, (i < sp u-320 ∨ sp u+744 ≤ i) → (i < u 10+8 ∨ u 10+12 ≤ i) →
    z i = codedRAM u m i

theorem failAt (ctx : Compressed domain u m work) (link : u 1 = address pc)
    (fixed : Fixed u t) (held : Before u m z)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+502) t z) : Rejected domain u m work pc s := by
  have := ctx.input.top
  have := ctx.frame
  have pop := hit.then_tail verifier_image (by decide) (zstd_block_return.reject rv _)
  obtain ⟨v,same,zero,back⟩ := zstd_block_return.finish verifier_image ctx.input.toStack link
    pop (fixed.keep (Preserved.put_reg _ 11 _ rfl)) (show 0 < 2^64 by decide)
    (m := m) (fun i l b => (held i (.inr l) (by omega)).trans (codedRAM.scratch u m i (.inr l)))
  refine ⟨_,v,z,same,zero,?_,back⟩
  intro i free log _
  exact (held i (by omega) log).trans ((codedRAM.scratch u m).outside ctx.input.space i (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Coded
