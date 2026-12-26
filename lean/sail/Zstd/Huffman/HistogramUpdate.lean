import Zstd.Huffman.HistogramIndex

/-! Each successful iteration increments one bin and adds the
    code-space contribution without wrapping a signed word. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Histogram

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {t v : Registers} {m a : RAM}
  {start fuel x : Nat} {ws done rest : List Nat}

def nextRegs (op : Alu) (v : Registers) (bin : Nat) :=
  put (addWeight op v bin) 17 (op.plus (v 17) 1)

private theorem fields (op : Alu) (v : Registers) (bin : Nat) :
    let r := nextRegs op v bin
    r 21 = op.plus (op.signed 32 bin) 1 ∧
    r 28 = op.plus (v 28) (2^64-1) ∧ r 16 = op.addWord (op.mask (v 30) (v 31)) (v 16) ∧
    r 17 = op.plus (v 17) 1 ∧ (∀ j, j ∉ [16,17,21,28,30] → r j = v j) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro j free
  simp at free
  simp only [nextRegs,addWeight,put,free,↓reduceIte]

private theorem lower (n delta : Nat) (small : n ≤ 255) (neg : delta = 2^64-1) :
    rv.plus (n+1) delta = n := by
  change add (n+1) delta = _
  unfold add
  omega

private theorem addExact (x y : Nat) (small : x+y < 2^31) :
    rv.addWord x y = y+x := by
  change addw x y = _
  unfold addw sx
  split <;> omega

theorem Indexed.advance (state : Indexed t v done x (x::rest).length)
    (top : t 2+520 < 2^64) (small : done.length+(x::rest).length ≤ 255) (good : x ≤ 11) :
    State t (nextRegs rv v (done.count x)) (done ++ [x]) rest.length ∧
      nextRegs rv v (done.count x) 21 = done.count x+1 := by
  obtain ⟨bin,left,total,cursor,keep⟩ := fields rv v (done.count x)
  have cap := state.bound
  have cost := state.cost
  have cnt : done.count x ≤ done.length := List.count_le_length
  simp only [List.length_cons] at small
  refine ⟨⟨⟨?_,state.work,state.next,state.left⟩,state.limit,state.one,state.table,?_,?_,?_,?_,?_⟩,?_⟩
  · intro j free
    exact (keep j (by simp at free; simp; omega)).trans (state.keep j free)
  · rw [total,state.amount,state.total,sum.append,addExact _ _ (by omega)]
  · rw [cursor,state.cursor]
    simp only [List.length_append,List.length_cons,List.length_nil]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [left,state.remaining,List.length_cons]
    exact lower _ _ (by omega) rfl
  · simp only [sum.append,List.length_append,List.length_cons,List.length_nil]
    omega
  · simp [List.all_append,state.good,good]
  rw [bin,show rv.signed 32 (done.count x) = done.count x from if_pos (by omega)]
  exact Nat.mod_eq_of_lt (by omega)


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Histogram
