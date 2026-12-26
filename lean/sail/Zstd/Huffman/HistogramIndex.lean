import Zstd.Huffman.HistogramState

/-! A zero weight still receives a histogram entry. The decrement
    and mask after the shift make its contribution to the sum zero. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Histogram

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {t r : Registers} {m a : RAM}
  {start fuel x : Nat} {ws done rest : List Nat}

theorem State.loaded (state : State t r done (x::rest).length) :
    State t (put r 29 x) done (x::rest).length := by
  refine ⟨⟨?_,state.work,state.next,state.left⟩,state.limit,state.one,state.table,state.total,
    state.cursor,state.remaining,state.bound,state.good⟩
  intro j free
  have ne : j ≠ 29 := by simp at free; omega
  rw [put,if_neg ne,state.keep j free]

theorem Code.readWeight (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+320) r a)
    (h : Input domain t m ws) (splitAt : ws = done ++ x::rest)
    (state : State t r done (x::rest).length) (bins : Bins t m a done) :
    Link.AtPC text domain s (fuel+2) (if 11 < x then start+502 else start+322)
      (put r 29 x) a := by
  have := h.small
  have := h.top
  have len : ws.length = done.length+1+rest.length := by simp [splitAt]; omega
  have val := h.data done.length x (by
    rw [splitAt,List.getElem?_append_right (by omega),Nat.sub_self]
    rfl)
  have read : readLE a 1 (t 2+212+done.length) = x := by
    rw [readLE,bins.outside _ (.inl (by omega)),val]
    simp [readLE]
  apply hit.then_segment image (by decide)
  rw [code.check,state.cursor,show rv.plus (t 2+212+done.length) 0 = t 2+212+done.length from
    Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun p lo hi => h.weights p (by omega) (by omega)) read ?_
  rw [state.limit]
  split <;> exact Link.Reaches.tail _ _ _ _

structure Indexed (t v : Registers) (done : List Nat) (x leftCount : Nat) : Prop
    extends State t v done leftCount where
  addr : v 29 = slot t x
  amount : rv.mask (v 30) (v 31) = Zstd.weightSize x
  cost : Zstd.weightSize x ≤ 1024

private theorem indexFields (op : Alu) (r : Registers) :
    let v := locate op r
    v 29 = op.plus (r 7) (op.left (r 29) 2) ∧
      v 30 = op.plus (op.ltU (r 29) 1) (2^64-1) ∧
      v 31 = op.leftWord (r 6) (op.plus (r 29) (2^64-1)) ∧
      (∀ j, j ∉ [29,30,31] → v j = r j) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro j free
  simp at free
  simp only [locate,put,free,↓reduceIte]

private theorem contribution (good : x ≤ 11) :
    rv.mask (rv.plus (rv.ltU x 1) (2^64-1)) (rv.leftWord 1 (rv.plus x (2^64-1))) =
      Zstd.weightSize x ∧ Zstd.weightSize x ≤ 1024 :=
  (show ∀ i : Fin 12, rv.mask (rv.plus (rv.ltU i.val 1) (2^64-1))
    (rv.leftWord 1 (rv.plus i.val (2^64-1))) = Zstd.weightSize i.val ∧
      Zstd.weightSize i.val ≤ 1024 by decide +kernel) ⟨x,by omega⟩

theorem State.indexed (state : State t r done (x::rest).length)
    (top : t 2+520 < 2^64) (good : x ≤ 11) (value : r 29 = x) :
    Indexed t (locate rv r) done x (x::rest).length := by
  obtain ⟨addr,mask,bit,keep⟩ := indexFields rv r
  refine ⟨⟨⟨?_,state.work,state.next,state.left⟩,state.limit,state.one,state.table,state.total,
    state.cursor,state.remaining,state.bound,state.good⟩,?_,?_,(contribution good).2⟩
  · intro j free
    exact (keep j (by simp at free; simp; omega)).trans (state.keep j free)
  · rw [addr,state.table,value,slot]
    change add _ (slli x 2) = _
    rw [slli,Nat.shiftLeft_eq,add]
    omega
  rw [mask,bit,value,state.one]
  exact (contribution good).1

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Histogram
