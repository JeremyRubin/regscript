import Zstd.Huffman.NibblesState

/-! At the loop head the cursor selects a single input byte. A high
    nibble takes an extra jump to rejoin the common store. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Nibbles

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {t r : Registers} {m : RAM}
  {start fuel n i : Nat}

theorem Code.select (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s (fuel+steps i) (start+296) r (unpack t m i))
    (layout : Layout domain t n) (state : State t r n i)
    (small : n ≤ 128) (inside : i < n) (enough : (n+1)/2 ≤ t 23) :
    ∃ u, State t u n i ∧ u 5 = i%2 ∧ u 17 = weight m (t 22) i ∧
      Link.AtPC text domain s (fuel+steps (i+1)-4) (start+292) u (unpack t m i) := by
  obtain ⟨fits,mapped,read⟩ := layout.load (m := m) inside enough
  obtain ⟨parity,half⟩ := Fse.extraShift (by omega : i < 256)
  have src : source rv r = t 22 + i/2 := by
    rw [source,state.keep 22 (by decide),state.index,half]
    exact Nat.mod_eq_of_lt fits
  let pair := (m (t 22 + i/2)).toNat
  let v := loaded rv r pair
  have odd : v 5 = i%2 := by
    change rv.mask (r 12) 1 = _
    rw [state.index,parity]
  have fetch : Link.AtPC text domain s (fuel+steps i+5)
      (if i%2 ≠ 0 then start+291 else start+301) v (unpack t m i) := by
    apply hit.then_segment image (by decide)
    rw [code.load,show rv.plus (source rv r) 0 = t 22 + i/2 by rw [src]; exact Nat.mod_eq_of_lt fits]
    refine Link.Reaches.load mapped read ?_
    dsimp only
    rw [show loaded rv r (m (t 22 + i/2)).toNat 5 = i%2 from odd]
    split <;> exact Link.Reaches.tail _ _ _ _
  let u := put v 17 (weight m (t 22) i)
  have fixed : State t u n i := by
    refine ⟨state.count,state.index,state.limit,state.dst,state.bytes,?_⟩
    intro j free
    have same := state.keep j free
    simp at free
    simp only [u,v,loaded,put,free,↓reduceIte,same]
  refine ⟨u,fixed,odd,rfl,?_⟩
  by_cases even : i%2 = 0
  · rw [if_neg (fun ne => ne even)] at fetch
    have high : rv.right (v 17) 4 = weight m (t 22) i := by
      change pair >>> 4 = _
      rw [Nat.shiftRight_eq_div_pow,weight,if_pos even]
    rw [show fuel+steps (i+1)-4 = fuel+steps i+5+2 by unfold steps; omega]
    apply fetch.then_tail image (by decide)
    rw [code.high,high]
  rw [if_pos even] at fetch
  have low : rv.mask (v 17) 15 = weight m (t 22) i := by
    rw [weight,if_neg even]
    exact Nat.and_two_pow_sub_one_eq_mod pair 4
  rw [show fuel+steps (i+1)-4 = fuel+steps i+5+1 by unfold steps; omega]
  apply fetch.then_tail image (by decide)
  rw [code.low,low]

theorem Code.store (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s (fuel+steps (i+1)-4) (start+292) r (unpack t m i))
    (layout : Layout domain t n) (state : State t r n i)
    (small : n ≤ 128) (inside : i < n) (value : r 17 = weight m (t 22) i) :
    State t (advance rv r) n (i+1) ∧
      Link.AtPC text domain s (fuel+steps (i+1))
        (if i+1 = n then start+303 else start+296) (advance rv r) (unpack t m (i+1)) := by
  have := layout.top
  have next : advance rv r 12 = i+1 := by
    change rv.plus (r 12) 1 = _
    rw [state.index]
    exact Nat.mod_eq_of_lt (by omega)
  constructor
  · refine ⟨state.count,next,state.limit,?_,state.bytes,?_⟩
    · change rv.plus (r 16) 1 = _
      rw [state.dst]
      exact Nat.mod_eq_of_lt (by omega)
    intro j free
    have same := state.keep j free
    simp at free
    simp only [advance,put,free,↓reduceIte,same]
  have step : fuel+steps (i+1) = fuel+steps (i+1)-4+4 := by unfold steps; omega
  rw [step,unpack.next]
  apply hit.then_segment image (by decide)
  rw [code.emit]
  dsimp only
  rw [state.dst,value,show rv.plus (t 2+212 + i) 0 = t 2+212 + i from Nat.mod_eq_of_lt (by omega),
    next,state.limit]
  refine Link.Reaches.store (show rv.byte (weight m (t 22) i) = weight m (t 22) i from
    Nat.mod_eq_of_lt (Nat.lt_trans (weight.small m (t 22) i) (by decide))) ?_
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Code.loop (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+296) r m)
    (layout : Layout domain t n) (state : State t r n 0)
    (small : n ≤ 128) (inside : i < n) (enough : (n+1)/2 ≤ t 23) :
    ∃ u, State t u n (i+1) ∧ u 5 = i%2 ∧ u 17 = weight m (t 22) i ∧
      Link.AtPC text domain s (fuel+steps (i+1))
        (if i+1 = n then start+303 else start+296) u (unpack t m (i+1)) := by
  induction i with
  | zero =>
    have ready : Link.AtPC text domain s (fuel+steps 0) (start+296) r (unpack t m 0) := by
      rw [unpack.empty]; exact hit
    obtain ⟨u,fixed,parity,val,go⟩ := code.select image ready layout state small inside enough
    obtain ⟨same,done⟩ := code.store image go layout fixed small inside val
    exact ⟨_,same,parity,val,done⟩
  | succ i ih =>
    obtain ⟨v,old,_,_,ready⟩ := ih (by omega)
    rw [if_neg (by omega)] at ready
    obtain ⟨u,fixed,parity,val,go⟩ := code.select image ready layout old small inside enough
    obtain ⟨same,done⟩ := code.store image go layout fixed small inside val
    exact ⟨_,same,parity,val,done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Nibbles
