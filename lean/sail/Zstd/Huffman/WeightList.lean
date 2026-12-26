import Zstd.Huffman.Ranked
import Zstd.Huffman.FseReadState

/-! Both weight representations preserve the sequence cursor and
    the payload beyond the weight prefix. Space below the block may
    have been used for a nested table read. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v w u t r : Registers} {m a z : RAM}
  {pc fuel : Nat} {body : List Byte}

  {j : Registers} {header n : Nat} {ws : List Nat} {b : RAM}

namespace Block

def WeightMemory (u : Registers) (m z : RAM) : Prop :=
  ∀ i, (i < sp u-320 ∨ sp u+96 ≤ i) → (i < sp u+212 ∨ sp u+744 ≤ i) → z i = m i

structure WeightList (domain : Nat → Prop) (u t j : Registers)
    (m z : RAM) (ws : List Nat) (size work : Nat) : Prop extends Fixed u j where
  input : Histogram.Input domain j z ws
  count : j 11 = ws.length
  state : j 10 = t 10
  output : j 13 = t 13
  limit : j 14 = t 14
  workspace : j 20 = work
  span : j 21 = size
  src : j 22 = t 12+1
  len : j 23 = t 23-1
  header : ∀ i, i ∈ [8,9,18,19] → j i = t i
  mem : WeightMemory u m z

theorem WeightList.packed (sizes : CodedSizes u t a)
    (desc : WeightHeader t r header (v 10)) (state : Nibbles.State r j n n)
    (small : n ≤ 255)
    (input : Histogram.Input domain j (Nibbles.unpack r m n) ws) :
    WeightList domain u t j m (Nibbles.unpack r m n) ws ((n+1)/2) (v 10) := by
  have fixed := desc.fixed sizes.toFixed
  have stable (i : Nat) (away : i ∉ [5,11,12,15,16,17,20,21,22,23]) : j i = t i := by
    simp at away
    exact (state.keep i (by simp; omega)).trans (desc.kept i (by simp; omega))
  refine ⟨state.fixed fixed,input,state.count.trans (state.limit.symm.trans input.count),
    stable 10 (by decide),stable 13 (by decide),stable 14 (by decide),
    (state.keep 20 (by decide)).trans desc.workspace,state.bytes,
    (state.keep 22 (by decide)).trans desc.data,(state.keep 23 (by decide)).trans desc.remaining,
    ?_,?_⟩
  · intro i mem
    apply stable
    simp at mem ⊢
    omega
  intro i _ away
  have := fixed.stack
  exact Nibbles.unpack.outside _ _ _ _ (by omega)

theorem WeightMemory.above (mem : WeightMemory u m z)
    (i : Nat) (lo : sp u+744 ≤ i) : z i = m i :=
  mem i (.inr (by omega)) (.inr lo)

theorem WeightKept.memory (kept : WeightKept u t m r a)
    (small : ws.length ≤ 255)
    (finish : ∀ i, (i < sp u+212 ∨ sp u+212+ws.length ≤ i) →
      (i < sp u+472 ∨ sp u+520 ≤ i) → z i = a i) :
    WeightMemory u m z := by
  intro i lo hi
  refine (finish i (by omega) (by omega)).trans ?_
  exact kept.outside i (by omega) (by omega) (by omega)

end Block


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
