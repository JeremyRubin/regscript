import Zstd.Huffman.LastWeightLogs

/-! The depth is stored before the power-of-two test. The positive
    residual fits in a signed word, so both subtractions are exact. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.LastWeight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {t r u : Registers} {a : RAM} {ws : List Nat}
  {text : List Nat} {start fuel : Nat} {s : Cpu}

private theorem residualFields (op : Alu) (u : Registers) :
    let x := op.subWord (op.leftWord (u 5) (u 17)) (u 16)
    residual op u 5 = x ∧ residual op u 16 = op.mask x (op.addWord x (2^64-1)) ∧
    residual op u 17 = u 17 ∧ residual op u 15 = u 15 ∧ Keep u (residual op u) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro j free
  simp at free
  simp only [residual,put,free,↓reduceIte]

private theorem pow (n : Nat) (small : n ≤ 11) :
    rv.leftWord 1 n = 2^n := by
  have bound : 2^n ≤ 2048 := Nat.pow_le_pow_right (by decide : 0 < 2) small
  change sllw _ _ = _
  rw [sllw,slli,Nat.mod_eq_of_lt (by omega : n < 32),Nat.shiftLeft_eq,Nat.one_mul,
    Nat.mod_eq_of_lt (by omega : 2^n < 2^64),Nat.mod_eq_of_lt (by omega : 2^n < 2^32),sx,if_pos (by omega)]

private theorem diff (x y : Nat) (hi : x ≤ 2048) (lo : y < x) : rv.subWord x y = x-y := by
  change subw x y = _
  unfold subw sx
  split <;> omega

private theorem prev (x delta : Nat) (range : 0 < x ∧ x < 2048) (neg : delta = 2^64-1) :
    rv.addWord x delta = x-1 := by
  change addw x delta = _
  unfold addw sx
  split <;> omega

private theorem powerTest {x : Nat} (pos : 0 < x) :
    rv.mask x (x-1) = 0 ↔ x = 2^x.log2 := by
  change x &&& (x-1) = 0 ↔ _
  rw [Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (Nat.ne_of_gt pos)]
  constructor
  · rintro ⟨k,rfl⟩
    rw [Nat.log2_two_pow]
  exact fun ok => ⟨_,ok⟩

theorem GuardCode.check (code : GuardCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+375) u a)
    (h : Input domain t r a ws) (d : Depth r u ws) :
    ∃ v, Keep r v ∧ v 15 = r 15 ∧ v 17 = LastWeight.log ws ∧ v 5 = gap ws ∧
      Link.AtPC text domain s (fuel+6)
        (if gap ws = 2^(gap ws).log2 then start+381 else start+502) v (logged t a ws) := by
  have fields := residualFields rv u
  dsimp only at fields
  rw [d.one,d.depth,d.total,pow _ h.logBound,diff _ _ h.powerBound h.strict,← gap,
    prev (gap ws) _ h.space rfl] at fields
  obtain ⟨left,test,stored,count,keep⟩ := fields
  refine ⟨_,d.keep.trans keep,count.trans d.count,stored,left,?_⟩
  have addr : rv.plus (t 10) 8 = t 10+8 := Nat.mod_eq_of_lt (by have := h.frameTop; omega)
  have value : rv.low (LastWeight.log ws) = LastWeight.log ws :=
    Nat.mod_eq_of_lt (by have := h.logBound; omega)
  apply hit.then_segment image (by decide)
  rw [code.test,d.keep 10 (by decide),h.frame,addr,d.depth]
  dsimp only
  refine Link.Reaches.store value ?_
  have iff : residual rv u 16 = 0 ↔ gap ws = 2^(gap ws).log2 := by
    rw [test]; exact powerTest h.space.1
  split
  · next bad =>
    rw [if_neg (mt iff.mpr bad)]
    exact Link.Reaches.tail _ _ _ _
  next ok =>
    rw [if_pos (iff.mp (by omega))]
    exact Link.Reaches.tail _ _ _ _

theorem logged.stable (t : Registers) (a : RAM) (ws : List Nat) :
    Stable t a (logged t a ws) ws :=
  fun _ away _ _ => store_outside _ _ _ _ _ away

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.LastWeight
