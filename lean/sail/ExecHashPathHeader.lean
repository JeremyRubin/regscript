import ExecHashPathPrice
import Link.StoreOrder
import WalkCharges
import ExecHashPathStartCode

/-! PATH keeps the activity inputs in the bottom of its frame.
  The node and sibling spans survive descriptor initialization. The
  first four descriptors are ready for a possible leaf invocation. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

open Verifier WalkBatch CSource.Charge

structure PathCounts (v : Registers) (m : RAM) (total depth leaf : Nat) : Prop where
  blocks : readLE m 8 (base v+24) = VM.blocks total
  padded : readLE m 8 (base v+32) = total + 72
  leafWord : readLE m 8 (base v+48) = leaf
  calls : readLE m 8 (base v+40) = depth + leaf

theorem PathCounts.keep {v : Registers} {m a : RAM} {total depth leaf : Nat}
    (h : PathCounts v m total depth leaf) (same : ∀ i, base v+16 ≤ i → i < base v+56 → a i = m i) :
    PathCounts v a total depth leaf :=
  ⟨(read_same _ _ fun i l r => same i (by omega) (by omega)).trans h.blocks,
   (read_same _ _ fun i l r => same i (by omega) (by omega)).trans h.padded,
   (read_same _ _ fun i l r => same i (by omega) (by omega)).trans h.leafWord,
   (read_same _ _ fun i l r => same i (by omega) (by omega)).trans h.calls⟩

structure PathHeader (v : Registers) (m : RAM)
    (prePtr preLen nodePtrIn sibling width size depth leaf : Nat) : Prop where
  bound : preLen+2*width+2*size ≤ 1024
  counts : PathCounts v m (preLen+2*width+2*size) depth leaf
  zero : readLE m 8 (base v+96) = 0
  siblings : readLE m 8 (base v+112) = sibling
  node : readLE m 8 (base v+128) = nodePtrIn
  len : readLE m 8 (base v+136) = size
  pre : readLE m 8 (base v+200) = prePtr
  preSize : readLE m 8 (base v+208) = preLen
  levelPtr : readLE m 8 (base v+216) = base v+96
  levelLen : readLE m 8 (base v+224) = width
  indexPtr : readLE m 8 (base v+232) = base v+88
  indexLen : readLE m 8 (base v+240) = width
  nodePtr : readLE m 8 (base v+248) = nodePtrIn
  nodeLen : readLE m 8 (base v+256) = size
  emptyPtr : readLE m 8 (base v+264) = 0
  emptyLen : readLE m 8 (base v+272) = 0

def pathRates (v : Registers) (m : RAM) (leaf total : Nat) :=
  let a := storeLE (storeLE m 8 (base v+32) (total+72)) 8 (base v+48) leaf
  storeLE a 8 (base v+24) (VM.blocks total)

def pathCounts (v : Registers) (m : RAM) (leaf depth total : Nat) :=
  storeLE (pathRates v m leaf total) 8 (base v+40) (depth+leaf)

def pathVectors (v : Registers) (m : RAM) (pre preLen node width size : Nat) :=
  let t := storeLE (storeLE m 8 (base v+200) pre) 8 (base v+208) preLen
  let t := storeLE (storeLE t 8 (base v+216) (base v+96)) 8 (base v+224) width
  let t := storeLE (storeLE t 8 (base v+232) (base v+88)) 8 (base v+240) width
  storeLE (storeLE t 8 (base v+248) node) 8 (base v+256) size

def pathDebit (v : Registers) (m : RAM) (paid : Work) :=
  let t := receipt v (storeLE m 8 (base v+96) 0) paid
  storeLE (storeLE t 8 (base v+264) 0) 8 (base v+272) 0

def pathInitial (v : Registers) (m : RAM) (paid : Work)
    (pre preLen node width size depth leaf : Nat) :=
  let a := pathCounts v m leaf depth (preLen+2*width+2*size)
  pathDebit v (pathVectors v a pre preLen node width size) paid

variable {v : Registers} {m : RAM} {paid : Work} {domain : Nat → Prop}
  {pc j pre preLen node sibling width size depth leaf total : Nat}

theorem pathCounts.keep (away : j < base v+16 ∨ base v+56 ≤ j) :
    pathCounts v m leaf depth total j = m j := by
  unfold pathCounts pathRates
  iterate 4 refine (store_outside _ _ _ _ _ (by omega)).trans ?_
  rfl

theorem pathVectors.keep (away : j < base v+200 ∨ base v+264 ≤ j) :
    pathVectors v m pre preLen node width size j = m j := by
  unfold pathVectors
  iterate 8 refine (store_outside _ _ _ _ _ (by omega)).trans ?_
  rfl

theorem pathDebit.keep (low : j < base v+96 ∨ base v+104 ≤ j)
    (high : j < base v+264 ∨ base v+280 ≤ j)
    (meter : j < v 10+16 ∨ v 10+24 ≤ j) : pathDebit v m paid j = m j := by
  unfold pathDebit
  iterate 2 refine (store_outside _ _ _ _ _ (by omega)).trans ?_
  exact (receipt_outside _ _ _ _ meter).trans (store_outside _ _ _ _ _ low)

theorem pathInitial.keep (away : j < base v+16 ∨ base v+280 ≤ j) :
    pathInitial v m paid pre preLen node width size depth leaf j = receipt v m paid j := by
  unfold pathInitial pathDebit
  iterate 2 refine (store_outside _ _ _ _ _ (by omega)).trans ?_
  have eq : ∀ a z : RAM, a j = z j → receipt v a paid j = receipt v z paid j := by
    intro a z same
    unfold receipt
    by_cases inside : v 10+16 ≤ j ∧ j < v 10+24
    · by_cases lo : j < v 10+20
      · iterate 2 rw [store_outside _ 4 (v 10+20) _ _ (by omega)]
        exact Link.store_inside (by omega) (by omega)
      exact Link.store_inside (by omega) (by omega)
    iterate 4 rw [store_outside _ _ _ _ _ (by omega)]
    exact same
  apply eq
  exact (store_outside _ _ _ _ _ (by omega)).trans
    ((pathVectors.keep (by omega)).trans (pathCounts.keep (by omega)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
