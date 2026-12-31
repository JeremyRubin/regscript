import Zstd.Paged.MatchGrowVerifier
import Zstd.Paged.MatchCopyState

/-! The doubling loop reads a full period already present at the
    destination. Only the final copy may be shorter than a period. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Verifier

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}
variable {dst src n k width step : Nat}

private theorem Span.choose (h : Span domain dst src dist n) (regs : CopyRegs w t dst dist n)
    (amount : t 22 = k) (less : k < n) (hit : Link.AtPC text domain s fuel (ZstdPC.copy+148) t m) :
    ∃ j r, CopyRegs w r dst dist n ∧ r 22 = k ∧ r 21 = min k (n-k) ∧
      Link.AtPC text domain s j (ZstdPC.copy+139) r m := by
  have := h.narrow
  have test := growCode.remainder rv t
  dsimp only at test
  have narrow : rv.addWord k 0 = k := by
    change addw k 0 = _
    rw [addw,Nat.add_zero,Nat.mod_eq_of_lt (by omega),sx,if_pos (by omega)]
  rw [regs.n,amount,subWordSmall (by omega) (by omega),narrow] at test
  let v := put (put t 10 (n-k)) 21 k
  have same : CopyRegs w v dst dist n := regs.keep (by
    intro i free; simp at free; simp only [v,put,free,↓reduceIte])
  change runSegment _ _ _ _ _ = if k < n-k then .tail (address (ZstdPC.copy+139)) v
    else .tail (address (ZstdPC.copy+151)) v at test
  split at test
  · rw [Nat.min_eq_left (by omega : k ≤ n-k)]
    exact ⟨_,v,same,amount,rfl,hit.then_tail verifier_image (by decide) test⟩
  rw [Nat.min_eq_right (by omega : n-k ≤ k)]
  have prep := hit.then_tail verifier_image (by decide) test
  have last := growCode.short rv v
  rw [show v 10 = n-k from rfl,
    show rv.plus (n-k) 0 = n-k from Nat.mod_eq_of_lt (by omega)] at last
  refine ⟨_,put v 21 (n-k),same.keep ?_,amount,rfl,
    prep.then_tail (k := 2) verifier_image (by decide) last⟩
  intro i free
  simp at free
  simp only [put,free,↓reduceIte]

private theorem Span.extended (h : Span domain dst src dist n)
    (regs : CopyRegs w t dst dist n)
    (amount : t 22 = k) (count : t 21 = step) (fits : k+step ≤ n)
    (hit : Resume domain s (ZstdPC.copy+146) t m) :
    ∃ j r, CopyRegs w r dst dist n ∧ r 22 = k+step ∧
      Link.AtPC text domain s j (if k+step ≥ n then ZstdPC.copy+194 else ZstdPC.copy+148) r m := by
  have := h.narrow
  have sum : rv.addWord step k = k+step := by
    change addw step k = _
    rw [addw,Nat.mod_eq_of_lt (by omega),sx,if_pos (by omega),Nat.add_comm]
  have test := growCode.advance rv t
  dsimp only at test
  rw [amount,count,sum,regs.n] at test
  change runSegment _ _ _ _ _ = if k+step ≥ n then .tail (address (ZstdPC.copy+194)) (put t 22 (k+step))
    else .tail (address (ZstdPC.copy+148)) (put t 22 (k+step)) at test
  have next : CopyRegs w (put t 22 (k+step)) dst dist n := regs.keep (by
    intro j free; simp at free; simp only [put,free,↓reduceIte])
  split at test <;> rename_i enough
  · rw [if_pos enough]
    obtain ⟨_,go⟩ := hit.then_tail (by decide) test
    exact ⟨_,_,next,rfl,go⟩
  rw [if_neg enough]
  obtain ⟨_,go⟩ := hit.then_tail (by decide) test
  exact ⟨_,_,next,rfl,go⟩

private theorem Span.extend (h : Span domain dst src dist n)
    (regs : CopyRegs w t dst dist n) (amount : t 22 = k) (count : t 21 = step)
    (fits : k+step ≤ n) (positive : 0 < step) (short : step ≤ k) (full : dist ∣ k)
    (hit : Link.AtPC text domain s fuel (ZstdPC.copy+139) t (period m dst src dist k)) :
    Link.ThroughMemory text domain (fun back => ∃ j r, CopyRegs w r dst dist n ∧ r 22 = k+step ∧
      Link.AtPC text domain back j (if k+step ≥ n then ZstdPC.copy+194 else ZstdPC.copy+148) r
        (period m dst src dist (k+step))) s := by
  let v := growArgs rv t
  have := h.room
  have := h.narrow
  have args := hit.then_tail verifier_image (by decide) (growCode.grow _ _)
  have next : CopyRegs w v dst dist n := regs.keep (by
    intro j free; simp at free; simp only [v,growArgs,put,free,↓reduceIte])
  have dstEq : v 10 = dst+k := by
    change rv.plus (t 20) (rv.right (rv.left (t 22) 32) 32) = _
    have round : rv.right (rv.left k 32) 32 = k := by
      change slli k 32 >>> 32 = _
      rw [slli,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
      omega
    rw [regs.dst,amount,round]
    exact Nat.mod_eq_of_lt (by omega)
  have srcEq : v 11 = dst := by
    change rv.plus (t 20) 0 = _
    rw [regs.dst]
    exact Nat.mod_eq_of_lt (by omega)
  have size : v 12 = step := by
    change rv.plus (t 21) 0 = _
    rw [count]
    exact Nat.mod_eq_of_lt (by omega)
  apply h.call args growCode.growCall dstEq srcEq size (by omega) (by omega)
    (.inr (by omega)) (by omega)
  intro back r ready ram same
  rw [period.extend m src dst full short] at ram
  exact .done (h.extended (next.restore same) ((same 22 (by decide) rfl).trans amount)
    ((same 21 (by decide) rfl).trans count) fits (.inl ⟨ready,ram⟩))

theorem Span.grow (h : Span domain dst src dist n) {s : Cpu} {t : Registers} {fuel k : Nat}
    (regs : CopyRegs w t dst dist n) (amount : t 22 = k)
    (less : k < n) (positive : 0 < k) (full : dist ∣ k)
    (hit : Link.AtPC text domain s fuel (ZstdPC.copy+148) t (period m dst src dist k)) :
    Link.ThroughMemory text domain (Done domain w (period m dst src dist n)) s := by
  obtain ⟨_,_,a,b,c,ready⟩ := h.choose regs amount less hit
  apply (h.extend a b c (by omega) (by omega) (by omega) full ready).bind
  rintro back ⟨_,_,held,used,path⟩
  split at path
  · rw [show k+min k (n-k) = n by omega] at path
    exact .done ⟨_,held.held,.inr ⟨_,path⟩⟩
  have again : dist ∣ k+min k (n-k) := by
    rw [Nat.min_eq_left (by omega : k ≤ n-k)]
    exact Nat.dvd_add full full
  exact h.grow held used (by omega) (by omega) again path
termination_by n-k
decreasing_by omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
