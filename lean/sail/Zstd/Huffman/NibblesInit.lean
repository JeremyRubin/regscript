import Zstd.Huffman.NibblesState

/-! Recover the unsigned size from the signed header load and
    calculate the number of packed bytes before entering the loop. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Nibbles

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {t : Registers} {header : Nat}

private theorem unsigned (high : 128 ≤ header) (small : header < 256) :
    rv.mask (rv.signed 8 header) 255 = header := by
  rw [show rv.mask (rv.signed 8 header) 255 = rv.signed 8 header%256 from
    Nat.and_two_pow_sub_one_eq_mod _ 8]
  change sx 8 header%256 = _
  rw [sx,if_neg (by omega)]
  omega

private theorem subtract (x k delta : Nat) (lo : k ≤ x) (hi : x < 256)
    (neg : delta = 2^64-k) : rv.plus x delta = x-k := by
  change add x delta = _
  unfold add
  omega

private theorem measureFields (op : Alu) (t : Registers) :
    let head := op.mask (t 21) 255
    let count := op.plus head (2^64-126)
    measure op t 11 = head ∧ measure op t 12 = count ∧
      measure op t 21 = op.shift count 1 ∧
      (∀ j, j ∉ [11,12,21] → measure op t j = t j) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro j free
  simp at free
  simp only [measure,put,free,↓reduceIte]

theorem measured (signed : t 21 = rv.signed 8 header) (high : 128 ≤ header) (small : header < 256) :
    measure rv t 11 = header ∧ measure rv t 12 = header-126 ∧
      measure rv t 21 = (header-127+1)/2 ∧
      (∀ j, j ∉ [11,12,21] → measure rv t j = t j) := by
  have fields := measureFields rv t
  dsimp only at fields
  rw [signed,unsigned high small,subtract header 126 _ (by omega) small rfl,
    (Fse.extraShift (by omega : header-126 < 256)).2] at fields
  rw [show header-127+1 = header-126 by omega]
  exact fields

private theorem initFields (op : Alu) (t : Registers) :
    let n := op.plus (t 11) (2^64-127)
    init op t 11 = n ∧ init op t 12 = op.plus 0 0 ∧
      init op t 15 = op.right (op.left n 32) 32 ∧ init op t 16 = op.plus (t 2) 212 ∧
      (∀ j, j ∉ [11,12,15,16] → init op t j = t j) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro j free
  simp at free
  simp only [init,put,free,↓reduceIte]

private theorem narrow (x : Nat) (small : x < 256) :
    rv.right (rv.left x 32) 32 = x := by
  change slli x 32 >>> 32 = _
  rw [slli,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

theorem initial (signed : t 21 = rv.signed 8 header) (high : 128 ≤ header)
    (small : header < 256) (top : t 2+212+(header-127) < 2^64) :
    State t (init rv (measure rv t)) (header-127) 0 := by
  obtain ⟨head,_,cnt,keep⟩ := measured signed high small
  have fields := initFields rv (measure rv t)
  dsimp only at fields
  rw [head,subtract header 127 _ (by omega) small rfl,narrow _ (by omega),
    keep 2 (by decide),show rv.plus (t 2) 212 = t 2+212 from Nat.mod_eq_of_lt (by omega)] at fields
  obtain ⟨count,index,limit,dst,same⟩ := fields
  refine ⟨count,index,limit,dst,(same 21 (by decide)).trans cnt,?_⟩
  intro j free
  simp at free
  exact (same j (by simp; omega)).trans (keep j (by simp; omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Nibbles
