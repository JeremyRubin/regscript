import Zstd.Sequence.CopyMatchFinish

/-! Check disjoint spans for each memcpy. The two destinations may
overlap because they use the same displacement from the source. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.CopyMatch

open Verifier
open FourHNative (nativeSchedule)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {w t : Registers} {m : RAM}
  {p d n fuel width : Nat}

private theorem Input.last (h : Input domain w p d n) (active : Active w t p)
    (widthReg : t 23 = width) (advance : t 19 = n-width) (fits : width ≤ n) (short : n ≤ d)
    (src : readLE m 8 (w 2+32) = p-d)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+944) t m) :
    Link.ThroughMemory text domain
      (Done domain w (Link.moveBytes m (p+(n-width)) (p-d+(n-width)) width)) s := by
  let v := lastArgs rv t (p-d)
  have := h.room
  have := h.stack
  have := h.backed
  have args : Link.AtPC text domain s (fuel+4) (ZstdPC.block+948) v m := by
    apply hit.then_segment verifier_image (by decide)
    rw [pair.last,active.stack,show rv.plus (w 2) 32 = w 2+32 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load h.slot src (Link.Reaches.tail _ _ _ _)
  have next : Active w v p := by
    apply active.update
    intro i free
    simp at free
    simp only [v,lastArgs,put,free,↓reduceIte]
  have dst : v 10 = p+(n-width) := by
    change rv.plus (t 24) (t 19) = _
    rw [active.dst,advance]
    exact Nat.mod_eq_of_lt (by omega)
  have base : v 11 = p-d+(n-width) := by
    change rv.plus (p-d) (t 19) = _
    rw [advance]
    exact Nat.mod_eq_of_lt (by omega)
  have amount : v 12 = width := by
    change rv.plus (t 23) 0 = _
    rw [widthReg]
    exact Nat.mod_eq_of_lt (by omega)
  apply h.call args pair.lastCall dst base amount (by omega) (by omega) (by omega)
  intro back r ready ram same
  exact .done (h.doneBack (next.restore same) ready ram)

private theorem widthSub (x k delta : Nat) (neg : delta = 2^64-k)
    (fits : k ≤ x) (small : x < 2^31) : rv.addWord x delta = x-k := by
  change addw x delta = _
  unfold addw sx
  split <;> omega

private theorem Pair.post (lane : Pair) (h : Input domain w p d n)
    (active : Active w t p) (remaining : t 19 = n-2) (wide : t 23 = lane.width)
    (fits : lane.width ≤ n) :
    let r := lane.suffix rv t
    Active w r p ∧ r 19 = n-lane.width ∧ r 23 = lane.width := by
  have := h.total
  dsimp only [Pair.suffix]
  split
  · next two => subst lane; exact ⟨active,remaining,wide⟩
  refine ⟨active.update ?_,?_,wide⟩
  · intro i free
    simp at free
    simp only [put,free,↓reduceIte]
  exact widthSub (t 21) lane.width _ rfl (by rw [active.len,h.len]; exact fits)
    (by rw [active.len,h.len]; omega) |>.trans (by rw [active.len,h.len])

theorem Input.paired (h : Input domain w p d n) (active : Active w t p)
    (remaining : t 19 = n-2) (lane : Pair) (fits : lane.width ≤ n) (cover : n ≤ 2*lane.width)
    (short : n ≤ d) (src : readLE m 8 (w 2+32) = p-d)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+lane.pc) t m) :
    Link.ThroughMemory text domain (Done domain w (nativeSchedule.run m p d n)) s := by
  let v := pairArgs rv t lane.width (p-d)
  have := h.room
  have := h.stack
  have := h.backed
  have args : Link.AtPC text domain s (fuel+4) (ZstdPC.block+lane.pc+4) v m := by
    apply hit.then_segment verifier_image (by decide)
    rw [pair.first lane,active.stack,show rv.plus (w 2) 32 = w 2+32 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load h.slot src (Link.Reaches.tail _ _ _ _)
  have next : Active w v p := by
    apply active.update
    intro i free
    simp at free
    simp only [v,pairArgs,put,free,↓reduceIte]
  have dst : v 10 = p := by
    change rv.plus (t 24) 0 = _
    rw [active.dst]
    exact Nat.mod_eq_of_lt (by omega)
  have amount : rv.plus 0 lane.width = lane.width :=
    (Nat.mod_eq_of_lt (show 0+lane.width < 2^64 by omega)).trans (Nat.zero_add _)
  apply h.call args (pair.firstCall lane) dst (show v 11 = p-d from rfl)
    (show v 12 = lane.width from amount) (by omega) (by omega) (by omega)
  intro back r ready ram same
  have path := started ready ram (show 0 < lane.steps by unfold Pair.steps; split <;> decide)
    (pair.next lane rv r)
  obtain ⟨after,offset,width⟩ := lane.post h (next.restore same)
    ((same 19 (by decide) rfl).trans remaining) ((same 23 (by decide) rfl).trans amount) fits
  have slot : readLE (Link.moveBytes m p (p-d) lane.width) 8 (w 2+32) = p-d := by
    have := h.apart
    exact (read_same 8 _ (fun i lo hi => show Link.moveBytes m p (p-d) lane.width i = m i
      from if_neg (by omega))).trans src
  have result := h.last after width offset fits short slot path
  rw [ends_eq m h.pos h.backed short fits cover] at result
  exact result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.CopyMatch
