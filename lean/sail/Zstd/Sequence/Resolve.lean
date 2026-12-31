import Zstd.Sequence.ResolveBranch

/-! Match the linked history update to the three components used by
Zstd.resolve. A new offset, a repeat, and a decrement all join at
+1182 with the selected distance in s7. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier RestrictedC

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM}
  {fuel frame first second third : Nat} {input : ByteArray} {left off : Nat}

private theorem resolveIndexValue (op : Alu) (w : Registers) :
    resolveIndex op w 11 = op.addWord (op.plus (w 23) (op.ltU (w 22) 1)) (2^64-1) := rfl

private theorem repeatIndex (value : 0 < w 23) (repeatCode : w 23 ≤ 3) :
    resolveIndex rv w 11 = w 23 - 1 + (w 22 == 0).toNat := by
  have empty : rv.ltU (w 22) 1 = (w 22 == 0).toNat := by
    change sltu (w 22) 1 = _
    cases lit : w 22 with
    | zero => rfl
    | succ n => simp [sltu]
  have flag : (w 22 == 0).toNat ≤ 1 := by cases (w 22 == 0) <;> decide
  rw [resolveIndexValue,empty,show rv.plus (w 23) (w 22 == 0).toNat = w 23 + (w 22 == 0).toNat from
      Nat.mod_eq_of_lt (by omega),lowerDistance _ 1 _ (by omega) (by omega) rfl]
  omega

theorem zstdResolveHistory
    (hit : Link.AtPC text domain s fuel (if 3 < w 23 then ZstdPC.block+1162 else ZstdPC.block+1153) w m)
    (slot : RecentSlot domain m (w 2) frame) (h : RecentAt domain m frame first second third)
    (ptr : w 18 = frame) (positive : 0 < first) (value : 0 < w 23) (small : w 23 < 2^31) :
    ResolveResult domain s (fuel+18) frame w m
      (resolveProgram.eval (w 23) (w 22 == 0) first second third) := by
  by_cases new : 3 < w 23
  · rw [if_pos new] at hit
    simpa [resolveProgram,OffsetProgram.eval,OffsetProgram.index,Nat.not_le.mpr new] using
      h.fresh hit ptr new small (show fuel+8 ≤ fuel+18 by omega)
  rw [if_neg new] at hit
  have old := Nat.le_of_not_lt new
  let t := resolveIndex rv w
  have same : ResolveKept w t := by
    intro i free
    simp at free
    simp only [t,resolveIndex,put,free,↓reduceIte]
  have idx : t 11 = w 23 - 1 + (w 22 == 0).toNat := repeatIndex value old
  have bound : t 11 ≤ 3 := by
    have flag : (w 22 == 0).toNat ≤ 1 := by cases (w 22 == 0) <;> decide
    omega
  have test := resolveLinked.index rv w
  change runSegment _ _ _ _ _ = if t 11 = 3 then .tail (address (ZstdPC.block+1165)) t
    else .tail (address (ZstdPC.block+1158)) t at test
  simp only [resolveProgram,OffsetProgram.eval,OffsetProgram.index,if_pos old,← idx]
  apply ResolveResult.pre (t := t) _ same
  by_cases dec : t 11 = 3
  · rw [if_pos dec] at test
    rw [if_neg (by omega : t 11 ≠ 0),if_pos dec,if_pos (by omega : 1 < t 11)]
    exact h.minus slot (hit.then_tail verifier_image (by decide) test) ptr positive (by omega)
  rw [if_neg dec] at test
  have start := hit.then_tail verifier_image (by decide) test
  have branch := resolveLinked.nonzero rv t
  by_cases zero : t 11 = 0
  · rw [if_neg (fun ne => ne zero)] at branch
    rw [if_pos zero]
    exact h.keep slot (start.then_tail (k := 1) verifier_image (by decide) branch) (by omega)
  rw [if_pos zero] at branch
  rw [if_neg zero,if_neg dec]
  have next := h.pick (w := t) slot (start.then_tail (k := 1) verifier_image (by decide) branch) ptr
    (by omega) (show fuel+5+1+12 ≤ fuel+18 by omega)
  by_cases one : t 11 = 1
  · simpa only [if_pos one,if_neg (by omega : ¬ t 11 > 1)] using next
  simpa only [if_neg one,if_pos (by omega : t 11 > 1)] using next

theorem zstdResolve (hit : Link.AtPC text domain s fuel (ZstdPC.block+1144) w m)
    (slot : RecentSlot domain m (w 2) frame) (h : RecentAt domain m frame first second third)
    (ptr : w 18 = frame) (apart : w 2+48 ≤ frame+24 ∨ frame+36 ≤ w 2+40)
    (positive : 0 < first) (symbol : w 10 = off) (word : w 13 = window input left 0)
    (small : off ≤ 17) (enough : off ≤ left) :
    let next := resolveProgram.eval (offsetValue input left off) (w 22 == 0) first second third
    ∃ n r z, n ≤ fuel+27 ∧ r 23 = next.1 ∧
      (∀ i, i ∉ [10,11,12,13,23] → r i = w i) ∧
      RecentAt domain z frame next.1 next.2.1 next.2.2 ∧
      (∀ i, i < frame+24 ∨ frame+36 ≤ i → z i = storeLE m 8 (w 2+40) (w 31) i) ∧
      Link.AtPC text domain s n (ZstdPC.block+1182) r z := by
  obtain ⟨t,value,same,start⟩ := zstdResolveOffset hit slot.fits symbol word small enough
  obtain ⟨pos,bound⟩ := offsetValue.bounds input left small
  have slots : RecentSlot domain (storeLE m 8 (w 2+40) (w 31)) (t 2) frame := by
    rw [same 2 (by decide)]
    exact slot.spill (w 31)
  have result := zstdResolveHistory start slots (h.spill _ apart)
    ((same 18 (by decide)).trans ptr) positive (by omega) (by omega)
  rw [value,same 22 (by decide)] at result
  obtain ⟨n,r,z,time,dist,held,recent,outside,done⟩ := result
  refine ⟨n,r,z,time,dist,?_,recent,outside,done⟩
  intro i free
  simp at free
  rw [held i (by simp; omega),same i (by simp; omega)]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
