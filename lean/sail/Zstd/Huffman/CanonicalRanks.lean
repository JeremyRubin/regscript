import Zstd.Huffman.CanonicalOffsets

/-! The offset loop processes ranks one through log in order, then
    resets the symbol index and reloads the weight-array pointer. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Canonical

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {v r : Registers} {m a : RAM}
  {ws : List Nat} {log i fuel start : Nat} {text : List Nat} {s : Cpu}

theorem RankCode.advance (code : RankCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+604) r a) (reg : Rank v r ws log i)
    (mem : Ranked v m a ws log i)
    (h : Input domain v m ws log) (more : i < log) :
    ∃ k u b, Rank v u ws log (i+1) ∧ Ranked v m b ws log (i+1) ∧
      Link.AtPC text domain s k (if i+1 ≠ log then start+604 else start+611) u b := by
  have next := Rank.step h reg more
  have high := h.rankBound (w := i+1) (by omega) (by omega)
  have := h.cap
  have lo := Nat.zero_lt_succ i
  obtain ⟨fits,mapped⟩ := h.address (Nat.succ_le_of_lt more)
  have stored := mem.read _ lo (Nat.succ_le_of_lt more)
  rw [if_neg (by omega)] at stored
  have val : rv.low (r 5) = rankStart ws (i+1) := by
    rw [reg.head]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fuel+7,_,_,next,Ranked.next h mem more,?_⟩
  apply hit.then_segment image (by decide)
  rw [code.update,reg.ptr,show rv.plus (Histogram.slot v (i+1)) 0 = Histogram.slot v (i+1) from Nat.mod_eq_of_lt fits]
  refine Link.Reaches.load mapped stored ?_
  dsimp only
  rw [next.ptr,reg.endPtr]
  refine Link.Reaches.store val ?_
  by_cases endOf : i+1 = log
  · rw [if_neg (by unfold Histogram.slot; omega),if_neg (by omega)]
    exact Link.Reaches.tail _ _ _ _
  rw [if_pos (by unfold Histogram.slot; omega),if_pos endOf]
  exact Link.Reaches.tail _ _ _ _

theorem RankCode.loop (code : RankCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+597) v m)
    (h : Input domain v m ws log) (more : i < log) :
    ∃ k u b, Rank v u ws log (i+1) ∧ Ranked v m b ws log (i+1) ∧
      Link.AtPC text domain s k (if i+1 ≠ log then start+604 else start+611) u b := by
  induction i with
  | zero =>
    have mem : Ranked v m m ws log 0 := by
      refine ⟨?_,fun _ _ => rfl⟩
      intro x lo hi
      rw [if_neg (by omega),h.counts x lo hi]
    exact code.advance image (hit.then_tail image (by decide) (code.setup rv v))
      h.initRank mem h more
  | succ j ih =>
    obtain ⟨_,_,_,reg,mem,go⟩ := ih (by omega)
    rw [if_pos (by omega)] at go
    exact code.advance image go reg mem h more

theorem RankCode.run (code : RankCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+597) v m)
    (h : Input domain v m ws log) :
    ∃ k u b, Symbol v u ws log 0 ∧ Progress v m b ws [] log ∧
      Link.AtPC text domain s k (start+621) u b := by
  have := h.lo
  obtain ⟨k,r,a,reg,mem,go⟩ := code.loop image hit h (by omega : log-1 < log)
  rw [show log-1+1 = log by omega] at reg mem go
  rw [if_neg (by omega)] at go
  have := h.length
  have := h.small
  have := h.top
  have step := code.check rv r
  rw [reg.limit,if_neg (by omega)] at step
  have first := (go.then_tail image (by decide) step).then_tail image (by decide) (code.first rv _)
  refine ⟨k+1+7,symbols rv r,a,⟨?_,?_,?_,reg.width,rfl,?_,rfl⟩,⟨fun p away _ => mem.outside p away,?_,?_⟩,first⟩
  · intro j free
    have keep := reg.keep j free
    simp at free
    simp only [symbols,put,free,↓reduceIte,keep]
  · change slli (r 16) 32 >>> 32 = _
    rw [reg.limit,slli,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    omega
  · change rv.plus (r 2) 472 = _
    rw [reg.keep 2 (by decide)]
    exact Nat.mod_eq_of_lt (by omega)
  · change rv.plus (r 2) 212 = _
    rw [reg.keep 2 (by decide)]
    exact Nat.mod_eq_of_lt (by omega)
  · intro x lo hi
    rw [mem.read x lo hi,if_pos hi]
    simp [cursor]
  intro before w after eq
  simp at eq

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Canonical
