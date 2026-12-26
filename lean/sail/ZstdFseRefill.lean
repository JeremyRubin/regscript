import ZstdFseRefillGuard

/-! The two possible load paths append the next little-endian bytes
    above the cached bits. A short field branches to failure before
    either load, even if the first of the two bytes would be available. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure Refilled (w : Registers) (m : RAM) (t : Registers) (n : Nat) : Prop where
  left : t 9 = w 9 - n
  next : t 24 = w 21 + n
  available : t 30 = w 30 + 8*n
  word : t 18 = readLE m n (w 21) * 2^w 30 + w 18
  fits : t 18 < 2^t 30
  kept : ∀ i, i ≠ 9 → i ≠ 11 → i ≠ 18 → i ≠ 21 → i ≠ 23 → i ≠ 24 → i ≠ 30 → t i = w i

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {w t : Registers} {fuel start n : Nat}

theorem Refilled.width (h : Refilled w m t n) : t 22 = w 22 :=
  h.kept 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem appendByte {x a bits : Nat} (byte : x < 256) (small : a ≤ 8)
    (lo : bits < 2^a) :
    rv.join (rv.leftWord x a) bits = x * 2^a + bits ∧ x * 2^a + bits < 2^(a+8) := by
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) small
  have hi := Nat.mul_le_mul_right (2^a) (show x+1 ≤ 256 by omega)
  rw [Nat.add_mul,Nat.one_mul] at hi
  constructor
  · change sllw x a ||| bits = _
    rw [sllw,Nat.mod_eq_of_lt (show a < 32 by omega),slli,Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),sx,if_pos (by omega),
      ← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt lo,Nat.shiftLeft_eq]
  · rw [Nat.pow_add,Nat.mul_comm (2^a)]
    omega

private theorem byteRegs (pos : 0 < w 9) (fits : w 21 + w 9 < 2^64)
    (small : w 30 ≤ 8) (lo : w 18 < 2^w 30) :
    let u := refillByte rv w (readLE m 1 (w 21))
    Refilled w m u 1 ∧ u 21 = w 21+1 := by
  have ptr : rv.plus (w 21) 1 = w 21+1 := Nat.mod_eq_of_lt (by omega)
  have left : rv.plus (w 9) (2^64-1) = w 9-1 := by
    change add _ _ = _
    rw [add,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  have more : rv.addWord (w 30) 8 = w 30+8 := by
    change addw _ _ = _
    rw [addw,Nat.mod_eq_of_lt (by omega),sx,if_pos (by omega)]
  have bits := appendByte (x := readLE m 1 (w 21)) (read_fits m 1 _) small lo
  dsimp only [refillByte]
  rw [ptr,more,left,bits.1]
  exact ⟨⟨rfl,rfl,rfl,rfl,bits.2,fun i a b c d _ e f => by simp [put,a,b,c,d,e,f]⟩,
    Nat.mod_eq_of_lt (show w 21+1 < 2^64 by omega)⟩

private theorem RefillCode.one (code : RefillCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+114) w m)
    (pos : 0 < w 9) (fits : w 21 + w 9 < 2^64) (cover : Mapped domain 1 (w 21))
    (small : w 30 ≤ 8) (lo : w 18 < 2^w 30) :
    ∃ t, Refilled w m t 1 ∧ t 21 = w 21+1 ∧ Link.AtPC text domain s (fuel+8)
      (if w 30+8 < w 22 then start+114 else start+122) t m := by
  let t := refillByte rv w (readLE m 1 (w 21))
  obtain ⟨out,ptr⟩ := byteRegs (m := m) pos fits small lo
  refine ⟨t,out,ptr,?_⟩
  apply hit.then_segment image (k := 8) (by decide)
  rw [code.load,show rv.plus (w 21) 0 = w 21 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load cover rfl ?_
  dsimp only
  rw [out.available,out.width]
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem Refilled.prepend {u : Registers} (out : Refilled t m u n) (g : GuardStable w t) :
    Refilled w m u n := by
  have left := g 9 (by decide) (by decide) (by decide)
  have ptr := g 21 (by decide) (by decide) (by decide)
  have bits := g 18 (by decide) (by decide) (by decide)
  have av := g 30 (by decide) (by decide) (by decide)
  refine ⟨by rw [out.left,left], by rw [out.next,ptr], by rw [out.available,av],
    by rw [out.word,ptr,bits,av], out.fits, ?_⟩
  exact fun i a b c d e f x => (out.kept i a b c d e f x).trans (g i b e f)

private theorem Refilled.twice {u : Registers} (first : Refilled w m t 1)
    (ptr : t 21 = w 21+1) (second : Refilled t m u 1) (empty : w 30 = 0) :
    Refilled w m u 2 := by
  refine ⟨by rw [second.left, first.left, Nat.sub_sub], by rw [second.next, ptr],
    by rw [second.available, first.available], ?_, second.fits, ?_⟩
  · rw [second.word,first.word,first.available,ptr,empty]
    simp only [readLE,Nat.mul_zero,Nat.add_zero,Nat.pow_zero,Nat.mul_one,Nat.zero_add]
    omega
  exact fun i a b c d e f x => (second.kept i a b c d e f x).trans (first.kept i a b c d e f x)

theorem RefillCode.run (code : RefillCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+100) w m)
    (pos : 0 < w 21) (fits : w 21 + w 9 < 2^64) (mapped : Mapped domain (w 9) (w 21))
    (need : w 30 < w 22) (small : w 22 ≤ 9) (lo : w 18 < 2^w 30) :
    ∃ k t, k ≤ 30 ∧
      if w 9 < refillCount (w 30) (w 22) then
        GuardStable w t ∧ Link.AtPC text domain s (fuel+k) (start+20) t m
      else Refilled w m t (refillCount (w 30) (w 22)) ∧
        Link.AtPC text domain s (fuel+k) (start+122) t m := by
  obtain ⟨j,r,b,g,h⟩ := code.preflight image hit pos fits need small
  by_cases short : w 9 < refillCount (w 30) (w 22)
  · rw [if_pos short] at h
    exact ⟨j,r,by omega,by rw [if_pos short]; exact ⟨g,h⟩⟩
  rw [if_neg short] at h
  simp only [if_neg short]
  have left := g 9 (by decide) (by decide) (by decide)
  have ptr := g 21 (by decide) (by decide) (by decide)
  have bits := g 18 (by decide) (by decide) (by decide)
  have av := g 30 (by decide) (by decide) (by decide)
  have wid := g 22 (by decide) (by decide) (by decide)
  unfold refillCount at short ⊢
  have nonempty : 0 < r 9 := by split at short <;> omega
  obtain ⟨u,first,next,one⟩ := code.one image h nonempty (by omega)
    (fun i l h => mapped i (by omega) (by omega)) (by omega) (by rwa [bits,av])
  rw [av,wid] at one
  split
  · next two =>
    rw [if_pos two] at short one
    have len := first.left
    have ready := first.available
    obtain ⟨v,second,_,done⟩ := code.one image one (by omega) (by omega)
      (fun i l h => mapped i (by omega) (by omega)) (by omega) first.fits
    rw [first.width,wid,if_neg (by omega)] at done
    exact ⟨j+16,v,by omega,(first.twice next second (by omega)).prepend g,
      by rw [← Nat.add_assoc]; exact done⟩
  next single =>
    rw [if_neg single] at one
    exact ⟨j+8,u,by omega,first.prepend g,by rw [← Nat.add_assoc]; exact one⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
