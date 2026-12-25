import ExecHashPathPrice
import Link.StoreOrder
import WalkLoopCharge
import ExecHashPathStartCode

/-! PATH keeps the two logical counters in the bottom of its frame.
  The node and sibling spans survive descriptor initialization. The
  first four descriptors are ready for a possible leaf invocation. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

open Verifier WalkBatch CSource.Charge

structure PathHeader (v : Registers) (m : RAM)
    (prePtr preLen nodePtrIn sibling width size depth leaf : Nat) : Prop where
  leafWord : readLE m 8 (base v+16) = leaf
  blocks : readLE m 8 (base v+24) = pathBlocks (preLen+2*width+2*size) size depth leaf
  zero : readLE m 8 (base v+72) = 0
  siblings : readLE m 8 (base v+88) = sibling
  node : readLE m 8 (base v+104) = nodePtrIn
  len : readLE m 8 (base v+112) = size
  pre : readLE m 8 (base v+168) = prePtr
  preSize : readLE m 8 (base v+176) = preLen
  levelPtr : readLE m 8 (base v+184) = base v+72
  levelLen : readLE m 8 (base v+192) = width
  indexPtr : readLE m 8 (base v+200) = base v+64
  indexLen : readLE m 8 (base v+208) = width
  nodePtr : readLE m 8 (base v+216) = nodePtrIn
  nodeLen : readLE m 8 (base v+224) = size
  emptyPtr : readLE m 8 (base v+232) = 0
  emptyLen : readLE m 8 (base v+240) = 0

def pathCounts (v : Registers) (m : RAM) (leaf blocks : Nat) :=
  storeLE (storeLE m 8 (base v+24) blocks) 8 (base v+16) leaf

def pathVectors (v : Registers) (m : RAM) (pre preLen node width size : Nat) :=
  let t := storeLE (storeLE m 8 (base v+168) pre) 8 (base v+176) preLen
  let t := storeLE (storeLE t 8 (base v+184) (base v+72)) 8 (base v+192) width
  let t := storeLE (storeLE t 8 (base v+200) (base v+64)) 8 (base v+208) width
  storeLE (storeLE t 8 (base v+216) node) 8 (base v+224) size

def pathDebit (v : Registers) (m : RAM) (paid : Work) :=
  let t := receipt v (storeLE m 8 (base v+72) 0) paid
  storeLE (storeLE t 8 (base v+232) 0) 8 (base v+240) 0

def pathInitial (v : Registers) (m : RAM) (paid : Work)
    (pre preLen node width size depth leaf : Nat) :=
  let a := pathCounts v m leaf (pathBlocks (preLen+2*width+2*size) size depth leaf)
  pathDebit v (pathVectors v a pre preLen node width size) paid

variable {v : Registers} {m : RAM} {paid : Work} {domain : Nat → Prop}
  {pc j pre preLen node sibling width size depth leaf blocks : Nat}

theorem pathCounts.keep (away : j < base v+16 ∨ base v+32 ≤ j) :
    pathCounts v m leaf blocks j = m j :=
  (store_outside _ _ _ _ _ (by omega)).trans (store_outside _ _ _ _ _ (by omega))

theorem pathVectors.keep (away : j < base v+168 ∨ base v+232 ≤ j) :
    pathVectors v m pre preLen node width size j = m j := by
  unfold pathVectors
  iterate 8 refine (store_outside _ _ _ _ _ (by omega)).trans ?_
  rfl

theorem pathDebit.keep (low : j < base v+72 ∨ base v+80 ≤ j)
    (high : j < base v+232 ∨ base v+248 ≤ j)
    (meter : j < v 10+16 ∨ v 10+24 ≤ j) : pathDebit v m paid j = m j := by
  unfold pathDebit
  iterate 2 refine (store_outside _ _ _ _ _ (by omega)).trans ?_
  exact (receipt_outside _ _ _ _ meter).trans (store_outside _ _ _ _ _ low)

theorem pathInitial.keep (away : j < base v+16 ∨ base v+248 ≤ j) :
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
