import Zstd.Sequence.CopyMatchFinish
import Zstd.Sequence.StatesBits

/-! The doubling loop copies from the start of the destination. Its
source is at most the initialized prefix. A partial last step need no
longer leave a multiple of the distance. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.CopyMatch

open Verifier
open FourHNative (nativeSchedule)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {s : Cpu} {w t : Registers} {m : RAM}
  {p d n fuel k step : Nat}

private theorem Input.choose (h : Input domain w p d n) (active : Active w t p)
    (amount : t 19 = k) (less : k < n)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1412) t m) :
    ∃ j r, Active w r p ∧ r 19 = k ∧ r 23 = min k (n-k) ∧
      Link.AtPC text domain s j (ZstdPC.block+1402) r m := by
  have := h.total
  have test := grow.choose rv t
  dsimp only at test
  rw [active.len,h.len,amount,wordDifference (by omega) (by omega),
    show rv.plus k 0 = k from Nat.mod_eq_of_lt (by omega)] at test
  let v := put (put t 10 (n-k)) 23 k
  have same : Active w v p := by
    apply active.update
    intro i free
    simp at free
    simp only [v,put,free,↓reduceIte]
  change runSegment _ _ _ _ _ = if k < n-k then .tail (address (ZstdPC.block+1402)) v
    else .tail (address (ZstdPC.block+1415)) v at test
  split at test
  · next low =>
    rw [Nat.min_eq_left (by omega : k ≤ n-k)]
    exact ⟨_,v,same,amount,rfl,hit.then_tail verifier_image (by decide) test⟩
  next high =>
    rw [Nat.min_eq_right (by omega : n-k ≤ k)]
    have prep := hit.then_tail verifier_image (by decide) test
    have last := grow.rest rv v
    rw [show v 10 = n-k from rfl,
      show rv.plus (n-k) 0 = n-k from Nat.mod_eq_of_lt (by omega)] at last
    refine ⟨_,put v 23 (n-k),same.update ?_,amount,rfl,prep.then_tail (k := 2) verifier_image (by decide) last⟩
    intro i free
    simp at free
    simp only [put,free,↓reduceIte]

private theorem Input.extended (h : Input domain w p d n) (active : Active w t p)
    (amount : t 19 = k) (count : t 23 = step) (fits : k+step ≤ n)
    (ready : Ready s t (ptr (ZstdPC.block+1410))) (ram : Covers s m domain) :
    ∃ r, Active w r p ∧ r 19 = k+step ∧
      Link.AtPC text domain s 2 (if k+step ≥ n then ZstdPC.block+950 else ZstdPC.block+1412) r m := by
  have := h.total
  have sum : rv.addWord step k = k+step := by
    change addw step k = _
    rw [addw,Nat.mod_eq_of_lt (by omega),sx,if_pos (by omega),Nat.add_comm]
  have test := grow.update rv t
  dsimp only at test
  rw [amount,count,sum,active.len,h.len] at test
  change runSegment _ _ _ _ _ = if k+step ≥ n then .tail (address (ZstdPC.block+950)) (put t 19 (k+step))
    else .tail (address (ZstdPC.block+1412)) (put t 19 (k+step)) at test
  refine ⟨put t 19 (k+step),active.update ?_,rfl,?_⟩
  · intro i free
    simp at free
    simp only [put,free,↓reduceIte]
  split at test <;> rename_i enough
  · rw [if_pos enough]
    exact started ready ram (by decide) test
  rw [if_neg enough]
  exact started ready ram (by decide) test

private theorem Input.extendCall (h : Input domain w p d n) (active : Active w t p)
    (amount : t 19 = k) (count : t 23 = step) (fits : k+step ≤ n) (short : step ≤ k)
    (period : d ∣ k)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1402) t (nativeSchedule.run m p d k)) :
    Link.ThroughMemory text domain (fun back => ∃ r, Active w r p ∧ r 19 = k+step ∧
      Link.AtPC text domain back 2 (if k+step ≥ n then ZstdPC.block+950 else ZstdPC.block+1412) r
        (nativeSchedule.run m p d (k+step))) s := by
  let v := extendArgs rv t
  have := h.room
  have := h.total
  have args := hit.then_tail verifier_image (by decide) (grow.extend rv t)
  have next : Active w v p := by
    apply active.update
    intro i free
    simp at free
    simp only [v,extendArgs,put,free,↓reduceIte]
  have dst : v 10 = p+k := by
    change rv.plus (t 24) (rv.right (rv.left (t 19) 32) 32) = _
    rw [active.dst,amount,CopyMatch.narrow k (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have src : v 11 = p := by
    change rv.plus (t 24) 0 = _
    rw [active.dst]
    exact Nat.mod_eq_of_lt (by omega)
  have width : v 12 = step := by
    change rv.right (rv.left (t 23) 32) 32 = _
    rw [count,CopyMatch.narrow step (by omega)]
  apply h.call args grow.extendCall dst src width (by omega) (by omega) (by omega)
  intro back r ready ram same
  rw [grow_eq m h.pos h.backed period short] at ram
  exact .done (h.extended (next.restore same) ((same 19 (by decide) rfl).trans amount)
    ((same 23 (by decide) rfl).trans count) fits ready ram)

theorem Input.loop (h : Input domain w p d n) {s : Cpu} {t : Registers} {fuel k : Nat}
    (active : Active w t p)
    (amount : t 19 = k) (less : k < n) (nonzero : 0 < k) (period : d ∣ k)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1412) t (nativeSchedule.run m p d k)) :
    Link.ThroughMemory text domain (Done domain w (nativeSchedule.run m p d n)) s := by
  obtain ⟨j,r,a,b,c,ready⟩ := h.choose active amount less hit
  apply (h.extendCall a b c (by omega) (by omega) period ready).bind
  intro back after
  obtain ⟨v,held,used,path⟩ := after
  split at path
  · rw [show k+min k (n-k) = n by omega] at path
    exact .done (h.doneFrom held path)
  have again : d ∣ k+min k (n-k) := by
    rw [Nat.min_eq_left (by omega : k ≤ n-k)]
    exact Nat.dvd_add period period
  exact h.loop held used (by omega) (by omega) again path
termination_by n-k
decreasing_by omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.CopyMatch
