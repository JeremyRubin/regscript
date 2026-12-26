import ZstdFseRefillCode

/-! The refill preflight in read_fse checks the last byte it will need.
    The lower bound on the requested width ensures a refill is needed.
    The upper bound limits the preflight to two possible last indices. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def refillCount (available width : Nat) := if available+8 < width then 2 else 1

private theorem indexTable : ∀ a : Fin 9, ∀ b : Fin 10,
    rv.shift (rv.plus (max (a.val+8) b.val) (rv.xor a.val (2^64-1))) 3 + 1 =
      refillCount a.val b.val := by decide +kernel

def GuardStable (w t : Registers) : Prop :=
  ∀ i, i ≠ 11 → i ≠ 23 → i ≠ 24 → t i = w i

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {w : Registers} {fuel start : Nat}

private theorem RefillCode.cap (code : RefillCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+100) w m)
    (pos : 0 < w 21) (fits : w 21 + w 9 < 2^64) :
    ∃ t, GuardStable w t ∧ t 11 = w 9 ∧ Link.AtPC text domain s (fuel+3) (start+103) t m := by
  have cap : ¬rv.minus 0 (w 21) < w 9 := by
    change ¬sub _ _ < _
    rw [sub, Nat.mod_eq_of_lt (by omega)]
    omega
  have h := code.limit rv w
  rw [if_neg cap] at h
  have next := hit.then_tail image (by decide) h
  have bound : rv.plus (w 9) 0 = w 9 := Nat.mod_eq_of_lt (by omega)
  exact ⟨_, fun i a _ _ => by simp [put,a], bound, next.then_tail image (by decide) (code.length rv _)⟩

private theorem RefillCode.pick (code : RefillCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+103) w m)
    (need : w 30 < w 22) (small : w 22 ≤ 9) :
    ∃ n t, n ≤ 4 ∧ GuardStable w t ∧ t 11 = w 11 ∧
      lastIndex rv t + 1 = refillCount (w 30) (w 22) ∧
      Link.AtPC text domain s (fuel+n) (start+107) t m := by
  have more : rv.addWord (w 30) 8 = w 30+8 := by
    change addw _ _ = _
    rw [addw, Nat.mod_eq_of_lt (by omega), sx, if_pos (by omega)]
  have want : rv.plus (w 22) 0 = w 22 := Nat.mod_eq_of_lt (by omega)
  have index := indexTable ⟨w 30,by omega⟩ ⟨w 22,by omega⟩
  dsimp only at index
  have h := code.width rv w
  rw [more, want] at h
  by_cases two : w 30+8 < w 22
  · rw [if_pos two] at h
    rw [Nat.max_eq_right (Nat.le_of_lt two)] at index
    exact ⟨3, put (put w 24 (w 30+8)) 23 (w 22), by decide, fun i _ b c => by simp [put,b,c], rfl, index, hit.then_tail image (by decide) h⟩
  rw [if_neg two] at h
  rw [Nat.max_eq_left (by omega)] at index
  have next := hit.then_tail image (by decide) h
  have one := code.cached rv (put (put w 24 (w 30+8)) 23 (w 22))
  rw [show rv.plus (put (put w 24 (w 30+8)) 23 (w 22) 24) 0 = w 30+8 from
    Nat.mod_eq_of_lt (show w 30+8 < 2^64 by omega)] at one
  exact ⟨4, put (put (put w 24 (w 30+8)) 23 (w 22)) 23 (w 30+8), by decide, fun i _ b c => by simp [put,b,c], rfl, index, next.then_tail image (by decide) one⟩

private theorem RefillCode.test (code : RefillCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+107) w m)
    (small : w 11 < 2^64) (last : lastIndex rv w ≤ 1) :
    ∃ n t, n ≤ 7 ∧ GuardStable w t ∧ Link.AtPC text domain s (fuel+n)
      (if w 11 ≤ lastIndex rv w then start+20 else start+114) t m := by
  have h := code.index rv w
  have len : rv.plus (w 11) 0 = w 11 := Nat.mod_eq_of_lt small
  let r := indexRegs rv w
  have same : r 11 = w 11 := rfl
  have keep : GuardStable w r := by
    intro i _ b c
    simp [r,indexRegs,put,b,c]
  by_cases short : w 11 < lastIndex rv w
  · rw [if_pos short] at h
    have next := hit.then_tail image (by decide) h
    have fail := code.guard rv r
    rw [if_pos (show r 11 = r 23 from len.symm)] at fail
    rw [if_pos (Nat.le_of_lt short)]
    exact ⟨6, r, by decide, keep, next.then_tail image (by decide) fail⟩
  rw [if_neg short] at h
  have next := hit.then_tail image (by decide) h
  have select := code.select rv r
  rw [show rv.plus (r 24) 0 = lastIndex rv w from Nat.mod_eq_of_lt (by change lastIndex rv w < _; omega)] at select
  have ready := next.then_tail image (by decide) select
  have check := code.guard rv (put r 23 (lastIndex rv w))
  simp only [put,show (11 : Nat) ≠ 23 by decide, ↓reduceIte,same] at check
  have stable : GuardStable w (put r 23 (lastIndex rv w)) := by
    intro i a b c
    rw [put,if_neg b,keep i a b c]
  refine ⟨7, _, by decide, stable, ?_⟩
  split
  · rw [if_pos (by omega)] at check
    exact ready.then_tail image (by decide) check
  · rw [if_neg (by omega)] at check
    exact ready.then_tail image (by decide) check

theorem RefillCode.preflight (code : RefillCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+100) w m)
    (pos : 0 < w 21) (fits : w 21 + w 9 < 2^64)
    (need : w 30 < w 22) (small : w 22 ≤ 9) :
    ∃ n t, n ≤ 14 ∧ GuardStable w t ∧ Link.AtPC text domain s (fuel+n)
      (if w 9 < refillCount (w 30) (w 22) then start+20 else start+114) t m := by
  obtain ⟨a, ka, len, first⟩ := code.cap image hit pos fits
  have av := ka 30 (by decide) (by decide) (by decide)
  have wid := ka 22 (by decide) (by decide) (by decide)
  obtain ⟨i,b,bi,kb,l,index,second⟩ := code.pick image first (by omega) (by omega)
  rw [av,wid] at index
  have low : lastIndex rv b ≤ 1 := by unfold refillCount at index; split at index <;> omega
  obtain ⟨j,c,bj,kc,next⟩ := code.test image second (by omega) low
  refine ⟨3 + i + j,c,by omega,fun k x y z => (kc k x y z).trans ((kb k x y z).trans (ka k x y z)),?_⟩
  rw [l,len] at next
  rw [← Nat.add_assoc, ← Nat.add_assoc, ← index]
  simp only [Nat.lt_succ_iff]
  exact next

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
