import ZstdFseSkipCode
import ZstdFseRefill

/-! Account for the cached and one-byte paths with the same two-bit
  extraction. All successful steps leave at most seven cached bits. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure SkipLoaded (w : Registers) (m : RAM) (r : Registers) : Prop where
  word : r 18 = skipWord w m
  width : r 30 = if w 30 < 2 then w 30+8 else w 30
  ptr : r 21 = if w 30 < 2 then w 21+1 else w 21
  endPtr : r 21 + r 9 = w 21 + w 9
  fits : r 18 < 2^(r 30)
  kept : ∀ i, i ≠ 9 → i ≠ 11 → i ≠ 18 → i ≠ 21 → i ≠ 30 → r i = w i

variable {domain : Nat → Prop} {w r t : Registers} {m : RAM}

theorem SkipLoaded.cached (h : SkipInput domain w) (ready : ¬w 30 < 2) : SkipLoaded w m w := by
  exact ⟨(if_neg ready).symm, (if_neg ready).symm, (if_neg ready).symm, rfl, h.bits, fun _ _ _ _ _ _ => rfl⟩

theorem SkipLoaded.read (h : SkipInput domain w) (few : w 30 < 2) (pos : w 9 ≠ 0)
    (room : w 21+1 < 2^64) :
    SkipLoaded w m (skipLoad rv (put w 11 0) (readLE m 1 (w 21))) := by
  have next : rv.plus (w 21) 1 = w 21+1 := Nat.mod_eq_of_lt room
  have left : rv.plus (w 9) (2^64-1) = w 9-1 := by
    have := h.left
    change (w 9+(2^64-1)) % 2^64 = _
    omega
  have more : rv.join (w 30) 8 = w 30+8 := by
    rcases (show w 30 = 0 ∨ w 30 = 1 by omega) with zero | one
    · rw [zero]; rfl
    rw [one]; rfl
  have bits := appendByte (x := readLE m 1 (w 21)) (read_fits m 1 _) (by omega) h.bits
  dsimp only [skipLoad]
  rw [show put w 11 0 9 = w 9 from rfl, show put w 11 0 21 = w 21 from rfl,
    show put w 11 0 30 = w 30 from rfl, show put w 11 0 18 = w 18 from rfl,
    left, next, more, bits.1]
  refine ⟨?_, (if_pos few).symm, (if_pos few).symm, ?_, bits.2, ?_⟩
  · exact (if_pos few).symm
  · change w 21+1 + (w 9-1) = _
    omega
  intro i a b c d e
  simp only [put,a,b,c,d,e,↓reduceIte]

theorem SkipLoaded.count (loaded : SkipLoaded w m r) (h : SkipInput domain w) :
    let t := skipCount rv r
    t 11 = skipWord w m % 4 ∧ t 22 = skipWord w m % 4 + w 22 := by
  have count : r 22 = w 22 := loaded.kept 22 (by decide) (by decide) (by decide) (by decide) (by decide)
  have field : rv.mask (r 18) 3 = skipWord w m % 4 := by
    rw [loaded.word]
    exact Nat.and_two_pow_sub_one_eq_mod _ 2
  have := h.bound
  dsimp only [skipCount]
  rw [count, field]
  refine ⟨rfl, ?_⟩
  change addw _ _ = _
  rw [addw, Nat.mod_eq_of_lt (by omega), sx, if_pos (by omega)]

private theorem SkipLoaded.widthBound (loaded : SkipLoaded w m r) (h : SkipInput domain w) :
    2 ≤ r 30 ∧ r 30 ≤ 9 := by
  have := h.cached
  rw [loaded.width]
  split <;> omega

private theorem SkipLoaded.shift (loaded : SkipLoaded w m r) (h : SkipInput domain w) :
    let t := skipShift rv (skipCount rv r)
    t 18 = r 18 / 4 ∧ t 30 = r 30-2 ∧ t 18 < 2^(t 30) := by
  obtain ⟨lo,hi⟩ := loaded.widthBound h
  have small : r 18 < 512 := Nat.lt_of_lt_of_le loaded.fits
    (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
  have shifted : rv.shift (r 18) 2 = r 18/4 := by
    change srlw _ _ = _
    rw [srlw,Nat.mod_eq_of_lt (show r 18 < 2^32 by omega),Nat.shiftRight_eq_div_pow,
      sx,if_pos (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
  have width : rv.addWord (r 30) (2^64-2) = r 30-2 := by
    have form : (r 30+(2^64-2)) % 2^32 = r 30-2 := by omega
    simp only [rv,addw,form]
    rw [sx,if_pos (by omega)]
  dsimp only [skipShift]
  rw [show skipCount rv r 30 = r 30 from rfl, show skipCount rv r 18 = r 18 from rfl,
    shifted,width]
  refine ⟨rfl,rfl,?_⟩
  change r 18 / 4 < 2^(r 30-2)
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 4),
    show 4 = 2^2 from rfl, ← Nat.pow_add, Nat.sub_add_cancel lo]
  exact loaded.fits

theorem SkipLoaded.overflow (loaded : SkipLoaded w m r) (e : skipExit w m = 20) :
    SkipResult w m (skipCount rv r) := by
  refine ⟨?_, by omega, by omega, by omega, by omega⟩
  intro i a b c d f g
  simp only [skipCount,put,b,f,↓reduceIte]
  exact loaded.kept i a b c d g

private theorem SkipLoaded.result (loaded : SkipLoaded w m r) (h : SkipInput domain w)
    (ok : ¬skipWord w m % 4 + w 22 ≥ w 15)
    (exit : skipExit w m = if skipWord w m % 4 = 3 then 166 else 163)
    (kept : ∀ i, i ≠ 9 → i ≠ 11 → i ≠ 18 → i ≠ 21 → i ≠ 22 → i ≠ 30 → t i = w i)
    (count : t 22 = skipWord w m % 4 + w 22)
    (ptr : t 21 = r 21) (left : t 9 = r 9)
    (bits : t 18 = r 18 / 4) (width : t 30 = r 30-2) (fit : t 18 < 2^(t 30)) :
    SkipResult w m t := by
  refine ⟨kept, ?_, ?_, ?_, ?_⟩
  · split at exit <;> omega
  · split at exit <;> omega
  · intro _
    have alphabet := kept 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have range := loaded.widthBound h
    refine ⟨by omega, by omega, by omega, fit, ?_, ?_⟩
    · rw [ptr,left]; exact loaded.endPtr
    rw [ptr,loaded.ptr]; split <;> omega
  exact fun _ => ⟨count, by rw [bits, loaded.word], by rw [width, loaded.width], ptr.trans loaded.ptr⟩

private theorem afterSkip (op : Alu) (r : Registers) :
    let t := skipShift op (skipCount op r)
    t 22 = skipCount op r 22 ∧ t 21 = r 21 ∧ t 9 = r 9 := ⟨rfl,rfl,rfl⟩

theorem SkipLoaded.finish (loaded : SkipLoaded w m r) (h : SkipInput domain w)
    (ok : ¬skipWord w m % 4 + w 22 ≥ w 15)
    (exit : skipExit w m = if skipWord w m % 4 = 3 then 166 else 163) :
    SkipResult w m (skipShift rv (skipCount rv r)) := by
  obtain ⟨bits,width,fit⟩ := loaded.shift h
  obtain ⟨count,ptr,left⟩ := afterSkip rv r
  refine loaded.result h ok exit ?_ (count.trans (loaded.count h).2) ptr left bits width fit
  intro i a b c d f g
  simp only [skipShift,skipCount,put,b,c,f,g,↓reduceIte]
  exact loaded.kept i a b c d g

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
