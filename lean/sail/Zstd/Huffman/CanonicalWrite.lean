import Zstd.Huffman.CanonicalSymbol

/-! Every pass of the innermost loop writes a packed halfword, advances
    the rank cursor by one and decrements the residual cell count. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Canonical

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {domain : Nat → Prop} {v r : Registers} {m a : RAM}
  {ws done rest : List Nat} {log w fuel start j : Nat} {text : List Nat} {s : Cpu}

private theorem emitFields (op : Alu) (r : Registers) :
    emit op r 29 = op.plus (r 29) 1 ∧ emit op r 30 = op.addWord (r 30) (2^64-1) ∧
    emit op r 31 = op.plus (r 20) (op.right (op.left (r 29) 32) 31) ∧
    (∀ i, i ∉ [29,30,31] → emit op r i = r i) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro i free
  simp at free
  simp only [emit,put,free,↓reduceIte]

private theorem oneLess (n delta : Nat) (pos : 0 < n) (hi : n ≤ 2048)
    (neg : delta = 2^64-1) : rv.addWord n delta = n-1 := by
  change addw n delta = _
  unfold addw sx
  split <;> omega

theorem Emitter.advance (h : Input domain v m ws log) (part : ws = done ++ w::rest)
    (pos : 0 < w) (reg : Emitter v r ws done log w j) (inside : j < 2^(w-1)) :
    Emitter v (emit rv r) ws done log w (j+1) ∧
      rv.plus (emit rv r 31) 0 = cell v (cursor ws done w+j) := by
  have := h.room part pos
  have size : 2^(w-1) ≤ 2^log := Nat.le_trans (Nat.le_add_left ..) (h.room part pos)
  have fits : cursor ws done w ≤ 2^log := Nat.le_trans (Nat.le_add_right ..) (h.room part pos)
  have := h.cap
  have top := h.endPtr
  unfold cell at top
  obtain ⟨next,remaining,address,keep⟩ := emitFields rv r
  refine ⟨⟨⟨?_,reg.count,reg.table,reg.depth,reg.index,reg.weights,reg.one⟩,reg.slot,
    reg.word,?_,?_⟩,?_⟩
  · intro i free
    exact (keep i (by simp at free; simp; omega)).trans (reg.keep i free)
  · rw [next,reg.current]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [remaining,reg.left,oneLess _ _ (by omega) (by omega) rfl,Nat.sub_sub]
  rw [address,reg.keep 20 (by decide),reg.current,cell]
  change add (add (v 20) (slli (cursor ws done w+j) 32 >>> 31)) 0 = _
  rw [slli,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  unfold add
  omega

theorem WriteCode.step (code : WriteCode (loadLinked text 0) start) (image : Link.Image text)
    (h : Input domain v m ws log) (part : ws = done ++ w::rest) (pos : 0 < w)
    (reg : Emitter v r ws done log w j) (inside : j < 2^(w-1))
    (hit : Link.AtPC text domain s fuel (start+632) r
      (stamp v a (cursor ws done w) (packed log done.length w) j)) :
    ∃ k t, Emitter v t ws done log w (j+1) ∧
      Link.AtPC text domain s k (if j+1 < 2^(w-1) then start+632 else start+639) t
        (stamp v a (cursor ws done w) (packed log done.length w) (j+1)) := by
  obtain ⟨state,addr⟩ := Emitter.advance h part pos reg inside
  have val : rv.half (r 28) = packed log done.length w := by
    rw [reg.word]
    exact Nat.mod_eq_of_lt (h.wordBound part)
  refine ⟨fuel+7,_,state,?_⟩
  rw [stamp]
  apply hit.then_segment image (by decide)
  rw [code rv r]
  dsimp only
  rw [state.left,addr]
  refine Link.Reaches.store val ?_
  by_cases more : j+1 < 2^(w-1)
  · rw [if_pos (by omega),if_pos more]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg (by omega),if_neg more]
  exact Link.Reaches.tail _ _ _ _

theorem WriteCode.run (code : WriteCode (loadLinked text 0) start) (image : Link.Image text)
    (h : Input domain v m ws log) (part : ws = done ++ w::rest) (pos : 0 < w)
    (reg : Emitter v r ws done log w 0) (hit : Link.AtPC text domain s fuel (start+632) r a) :
    ∃ k t, Emitter v t ws done log w (2^(w-1)) ∧
      Link.AtPC text domain s k (start+639) t
        (stamp v a (cursor ws done w) (packed log done.length w) (2^(w-1))) := by
  have loop (i : Nat) (inside : i < 2^(w-1)) :
      ∃ k t, Emitter v t ws done log w (i+1) ∧
        Link.AtPC text domain s k (if i+1 < 2^(w-1) then start+632 else start+639) t
          (stamp v a (cursor ws done w) (packed log done.length w) (i+1)) := by
    induction i with
    | zero => exact code.step image h part pos reg inside hit
    | succ i ih =>
      obtain ⟨k,t,state,go⟩ := ih (by omega)
      rw [if_pos inside] at go
      exact code.step image h part pos state inside go
  have := Nat.two_pow_pos (w-1)
  have doneAll := loop (2^(w-1)-1) (by omega)
  rw [Nat.sub_add_cancel this,if_neg (by omega)] at doneAll
  exact doneAll

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Canonical
