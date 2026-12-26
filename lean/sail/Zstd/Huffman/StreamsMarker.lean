import Zstd.Huffman.StreamsMarkerCode
import RegScript.RVZstdLog

/-! A marker byte of one bypasses all population-count instructions.
    Each other nonzero byte takes the full logarithm path. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Streams

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v t u r : Registers}
  {m a b : RAM} {input : ByteArray} {start fuel : Nat}

variable {pc p src cmp d x y : Nat}

private def marker (op : Alu) (v : Registers) (src d x y : Nat) :=
  count op (pairs op (spread op v src d x y) d x y) d x y

private theorem marker.value (op : Alu) (v : Registers)
    (dx : d ≠ x) (xy : x ≠ y) :
    marker op v src d x y d = RVZstd.log8 op (v src) := by
  simp only [marker,count,pairs,spread,put,xy,Ne.symm dx,↓reduceIte]
  rfl

private theorem marker.keep (op : Alu) (v : Registers)
    {i : Nat} (free : i ∉ [d,x,y]) : marker op v src d x y i = v i := by
  simp at free
  have half : i ≠ (if src = d then x else d) := by split <;> simp [free]
  simp only [marker,count,pairs,spread,put,free,half,↓reduceIte]

theorem MarkerCode.run (code : MarkerCode (loadLinked text 0) pc p src cmp d x y)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel pc v m)
    (dx : d ≠ x) (xy : x ≠ y)
    (one : v cmp = 1) (positive : 0 < v src) (byte : v src < 256) :
    ∃ k t, t d = (v src).log2 ∧ (∀ i, i ∉ [d,x,y] → t i = v i) ∧
      Link.AtPC text domain s k (p+28) t m := by
  have branch := code.branch rv v
  rw [one] at branch
  by_cases unit : v src = 1
  · rw [if_neg (fun ne => ne unit)] at branch
    have ready := hit.then_tail image (by decide) branch
    refine ⟨_,_,?_,?_,ready.then_tail image (by decide) (code.unit rv _)⟩
    · rw [unit,put,if_pos rfl]; rfl
    intro i free
    simp at free
    rw [put,if_neg free.1]
  rw [if_pos unit] at branch
  have lo := (hit.then_tail image (by decide) branch).then_tail image (by decide) (code.spread rv _)
  have mid := lo.then_tail image (by decide) (code.pairs rv _)
  have high := mid.then_tail image (by decide) (code.count rv _)
  exact ⟨_,marker rv v src d x y,(marker.value rv v dx xy).trans (RVZstd.log8_eq positive byte),
    fun _ free => marker.keep rv v free,high⟩

theorem bits {n x : Nat} (small : n ≤ 131072) (positive : 0 < x) (byte : x < 256) :
    rv.plus x.log2 (rv.left n 3) = 8*n+x.log2 ∧ 8*n+x.log2 < 2^32 := by
  have lo : x.log2 < 8 := (Nat.log2_lt (Nat.ne_of_gt positive)).mpr byte
  change add _ (slli _ 3) = _ ∧ _
  rw [add,slli,Nat.shiftLeft_eq]
  omega


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Streams
