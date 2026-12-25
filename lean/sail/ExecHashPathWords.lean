import ExecHashPathHeader

/-! Read back each descriptor field and both spilled activity counters
  after the debit. The sibling and node descriptors remain unchanged. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Verifier WalkBatch CSource.Charge

variable {v : Registers} {m : RAM} {domain : Nat → Prop}
  {pc pre preLen node sibling width size depth leaf : Nat}

private theorem pathVectors.words (stack : Stack domain v pc) (m : RAM)
    (prefixFits : pre < 2^64) (lenFits : preLen < 2^64) (sourceFits : node < 2^64)
    (widthFits : width < 2^64) (sizeFits : size < 2^64) :
    let a := pathVectors v m pre preLen node width size
    readLE a 8 (base v+168) = pre ∧ readLE a 8 (base v+176) = preLen ∧
      readLE a 8 (base v+184) = base v+72 ∧ readLE a 8 (base v+192) = width ∧
      readLE a 8 (base v+200) = base v+64 ∧ readLE a 8 (base v+208) = width ∧
      readLE a 8 (base v+216) = node ∧ readLE a 8 (base v+224) = size := by
  have := stack.top
  have := stack.fits 2
  dsimp only [pathVectors]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · iterate 7 refine (read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (by omega)
  · iterate 6 refine (read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (by omega)
  · iterate 5 refine (read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (by omega)
  · iterate 4 refine (read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (by omega)
  · iterate 3 refine (read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (by omega)
  · iterate 2 refine (read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (by omega)
  · iterate 1 refine (read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (by omega)
  exact read_store _ _ _ _ (by omega)

theorem pathInitial.header (stack : Stack domain v pc) (paid : Work)
    (above : v 2 ≤ v 10)
    (ptr : readLE m 8 (base v+1192) = pre) (length : readLE m 8 (base v+1200) = preLen)
    (seed : readLE m 8 (base v+104) = node) (len : readLE m 8 (base v+112) = size)
    (rest : readLE m 8 (base v+88) = sibling) (wide : width ≤ 8)
    (levels : depth ≤ 127) (single : leaf ≤ 1) (room : preLen+2*width+2*size ≤ 1024) :
    PathHeader v (pathInitial v m paid pre preLen node width size depth leaf)
      pre preLen node sibling width size depth leaf := by
  let blocks := pathBlocks (preLen+2*width+2*size) size depth leaf
  let x := pathCounts v m leaf blocks
  let y := pathVectors v x pre preLen node width size
  have := stack.top
  have per : VM.blocks (preLen+2*width+2*size) ≤ 17 := by unfold VM.blocks; omega
  have small : VM.blocks (preLen+2*width+2*size-size) ≤ 17 := by unfold VM.blocks; omega
  have fit : blocks < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul levels per)
      (Nat.mul_le_mul single small)) (by decide)
  have fits {p n : Nat} (eq : readLE m 8 p = n) : n < 2^64 := by
    rw [← eq]
    exact read_fits _ _ _
  obtain ⟨a,b,c,d,f,g,h,k⟩ := pathVectors.words stack x (fits ptr) (fits length) (fits seed)
    (width := width) (by omega) (fits len)
  have read (off : Nat) (steady : off+8 ≤ 72 ∨ 80 ≤ off) (hi : off+8 ≤ 232) :
      readLE (pathDebit v y paid) 8 (base v+off) = readLE y 8 (base v+off) :=
    read_same _ _ fun i lo hi' => pathDebit.keep (by omega) (by omega) (by omega)
  have prior (off : Nat) (hi : off+8 ≤ 168) :
      readLE y 8 (base v+off) = readLE x 8 (base v+off) :=
    read_same _ _ fun i lo hi' => pathVectors.keep (by omega)
  have old (off : Nat) (lo : 80 ≤ off) (hi : off+8 ≤ 168) :
      readLE (pathDebit v y paid) 8 (base v+off) = readLE m 8 (base v+off) :=
    (read off (by omega) (by omega)).trans ((prior off hi).trans
      (read_same _ _ fun i l h => pathCounts.keep (by omega)))
  refine ⟨(read 16 (by decide) (by decide)).trans ((prior 16 (by decide)).trans ?_),
    (read 24 (by decide) (by decide)).trans ((prior 24 (by decide)).trans ?_), ?_,
    (old 88 (by decide) (by decide)).trans rest, (old 104 (by decide) (by decide)).trans seed,
    (old 112 (by decide) (by decide)).trans len,
    (read 168 (by decide) (by decide)).trans a, (read 176 (by decide) (by decide)).trans b,
    (read 184 (by decide) (by decide)).trans c, (read 192 (by decide) (by decide)).trans d,
    (read 200 (by decide) (by decide)).trans f, (read 208 (by decide) (by decide)).trans g,
    (read 216 (by decide) (by decide)).trans h, (read 224 (by decide) (by decide)).trans k, ?_, ?_⟩
  · exact read_store _ _ _ _ (by omega)
  · unfold x pathCounts
    exact (read_disjoint _ _ _ _ _ _ (by omega)).trans (read_store _ _ _ _ fit)
  · change readLE (pathDebit v y paid) 8 (base v+72) = 0
    unfold pathDebit
    iterate 2 refine (read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact (read_same _ _ fun i lo hi => receipt_outside _ _ _ _ (by omega)).trans
      (read_store _ _ _ _ (by decide))
  · change readLE (pathDebit v y paid) 8 (base v+232) = 0
    unfold pathDebit
    exact (read_disjoint _ _ _ _ _ _ (by omega)).trans (read_store _ _ _ _ (by decide))
  exact read_store _ _ _ _ (by decide)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
