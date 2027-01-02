import ExecHashPathHeader

/-! Read back each descriptor field and the spilled activity inputs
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
    readLE a 8 (base v+200) = pre ∧ readLE a 8 (base v+208) = preLen ∧
      readLE a 8 (base v+216) = base v+96 ∧ readLE a 8 (base v+224) = width ∧
      readLE a 8 (base v+232) = base v+88 ∧ readLE a 8 (base v+240) = width ∧
      readLE a 8 (base v+248) = node ∧ readLE a 8 (base v+256) = size := by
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
    (ptr : readLE m 8 (base v+1224) = pre) (length : readLE m 8 (base v+1232) = preLen)
    (seed : readLE m 8 (base v+128) = node) (len : readLE m 8 (base v+136) = size)
    (rest : readLE m 8 (base v+112) = sibling) (wide : width ≤ 8)
    (levels : depth ≤ 127) (single : leaf ≤ 1) (room : preLen+2*width+2*size ≤ 1024) :
    PathHeader v (pathInitial v m paid pre preLen node width size depth leaf)
      pre preLen node sibling width size depth leaf := by
  let x := pathCounts v m leaf depth (preLen+2*width+2*size)
  let y := pathVectors v x pre preLen node width size
  have := stack.top
  have per : VM.blocks (preLen+2*width+2*size) ≤ 17 := by unfold VM.blocks; omega
  have fits {p n : Nat} (eq : readLE m 8 p = n) : n < 2^64 := by
    rw [← eq]
    exact read_fits _ _ _
  obtain ⟨a,b,c,d,f,g,h,k⟩ := pathVectors.words stack x (fits ptr) (fits length) (fits seed)
    (width := width) (by omega) (fits len)
  have read (off : Nat) (steady : off+8 ≤ 96 ∨ 104 ≤ off) (hi : off+8 ≤ 264) :
      readLE (pathDebit v y paid) 8 (base v+off) = readLE y 8 (base v+off) :=
    read_same _ _ fun i lo hi' => pathDebit.keep (by omega) (by omega) (by omega)
  have prior (off : Nat) (hi : off+8 ≤ 200) :
      readLE y 8 (base v+off) = readLE x 8 (base v+off) :=
    read_same _ _ fun i lo hi' => pathVectors.keep (by omega)
  have old (off : Nat) (lo : 104 ≤ off) (hi : off+8 ≤ 200) :
      readLE (pathDebit v y paid) 8 (base v+off) = readLE m 8 (base v+off) :=
    (read off (by omega) (by omega)).trans ((prior off hi).trans
      (read_same _ _ fun i l h => pathCounts.keep (by omega)))
  have counts : PathCounts v x (preLen+2*width+2*size) depth leaf := by
    unfold x pathCounts pathRates
    constructor
    · exact (read_disjoint _ _ _ _ _ _ (by omega)).trans (read_store _ _ _ _ (by omega))
    · iterate 3 refine (read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
      exact read_store _ _ _ _ (by omega)
    · iterate 2 refine (read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
      exact read_store _ _ _ _ (by omega)
    exact read_store _ _ _ _ (by omega)
  refine ⟨room, counts.keep ?_, ?_,
    (old 112 (by decide) (by decide)).trans rest, (old 128 (by decide) (by decide)).trans seed,
    (old 136 (by decide) (by decide)).trans len,
    (read 200 (by decide) (by decide)).trans a, (read 208 (by decide) (by decide)).trans b,
    (read 216 (by decide) (by decide)).trans c, (read 224 (by decide) (by decide)).trans d,
    (read 232 (by decide) (by decide)).trans f, (read 240 (by decide) (by decide)).trans g,
    (read 248 (by decide) (by decide)).trans h, (read 256 (by decide) (by decide)).trans k, ?_, ?_⟩
  · intro i lo hi
    exact (pathDebit.keep (by omega) (by omega) (by omega)).trans (pathVectors.keep (by omega))
  · change readLE (pathDebit v y paid) 8 (base v+96) = 0
    unfold pathDebit
    iterate 2 refine (read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact (read_same _ _ fun i lo hi => receipt_outside _ _ _ _ (by omega)).trans
      (read_store _ _ _ _ (by decide))
  · change readLE (pathDebit v y paid) 8 (base v+264) = 0
    unfold pathDebit
    exact (read_disjoint _ _ _ _ _ _ (by omega)).trans (read_store _ _ _ _ (by decide))
  exact read_store _ _ _ _ (by decide)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
