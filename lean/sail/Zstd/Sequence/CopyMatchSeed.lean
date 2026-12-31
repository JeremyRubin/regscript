import Zstd.Sequence.CopyMatchGrow

/-! The seed is the smaller of distance and length. Only the strict
overlap case enters the growth loop, with one full period available. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.CopyMatch

open Verifier
open FourHNative (nativeSchedule)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {w t : Registers} {m : RAM} {p d n fuel : Nat}

private theorem Input.limit (h : Input domain w p d n) (active : Active w t p)
    (dist : t 23 = d) (hit : Link.AtPC text domain s fuel (ZstdPC.block+1391) t m) :
    ∃ j r, Active w r p ∧ r 19 = min n d ∧ r 23 = d ∧
      Link.AtPC text domain s j (ZstdPC.block+1394) r m := by
  have := h.narrow
  have := h.total
  have test := grow.limit rv t
  dsimp only at test
  rw [dist,active.len,h.len,show rv.plus d 0 = d from Nat.mod_eq_of_lt (by omega)] at test
  have next : Active w (put t 19 d) p := by
    apply active.update
    intro i free
    simp at free
    exact if_neg free.2.2.2.1
  by_cases short : d < n
  · rw [if_pos short] at test
    rw [Nat.min_eq_right (Nat.le_of_lt short)]
    exact ⟨_,_,next,rfl,dist,hit.then_tail verifier_image (by decide) test⟩
  rw [if_neg short] at test
  rw [Nat.min_eq_left (Nat.le_of_not_lt short)]
  have suffix := grow.all rv (put t 19 d)
  rw [next.len,h.len,show rv.plus n 0 = n from Nat.mod_eq_of_lt (by omega)] at suffix
  have start := hit.then_tail verifier_image (by decide) test
  refine ⟨_,put (put t 19 d) 19 n,next.update ?_,rfl,dist,
    start.then_tail (k := 1) verifier_image (by decide) suffix⟩
  intro i free
  simp at free
  exact if_neg free.2.2.2.1

theorem Input.seed (h : Input domain w p d n) (active : Active w t p)
    (dist : t 23 = d) (src : readLE m 8 (w 2+32) = p-d)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1391) t m) :
    Link.ThroughMemory text domain (Done domain w (nativeSchedule.run m p d n)) s := by
  obtain ⟨j,r,same,seed,offset,load⟩ := h.limit active dist hit
  let v := seedArgs rv r (p-d)
  have := h.total
  have := h.backed
  have := h.room
  have := h.stack
  have args : Link.AtPC text domain s (j+4) (ZstdPC.block+1398) v m := by
    apply load.then_segment verifier_image (by decide)
    rw [grow.seed,same.stack,show rv.plus (w 2) 32 = w 2+32 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load h.slot src (Link.Reaches.tail _ _ _ _)
  have next : Active w v p := by
    apply same.update
    intro i free
    simp at free
    simp only [v,seedArgs,put,free,↓reduceIte]
  have dst : v 10 = p := by
    change rv.plus (r 24) 0 = _
    rw [same.dst]
    exact Nat.mod_eq_of_lt (by omega)
  have width : v 12 = min n d := by
    change rv.right (rv.left (r 19) 32) 32 = _
    rw [seed,CopyMatch.narrow _ (by omega)]
  apply h.call args grow.seedCall dst (show v 11 = p-d from rfl) width (by omega) (by omega) (by omega)
  intro back b ready ram hold
  rw [seed_eq m h.pos h.backed (Nat.min_le_right n d)] at ram
  have kept := next.restore hold
  have test := grow.more rv b
  rw [(hold 23 (by decide) rfl).trans offset,kept.len,h.len] at test
  by_cases short : d < n
  · rw [if_pos short] at test
    have amount := (hold 19 (by decide) rfl).trans seed
    rw [Nat.min_eq_right (Nat.le_of_lt short)] at amount ram
    exact h.loop kept amount short h.pos (Nat.dvd_refl _) (started ready ram (by decide) test)
  rw [if_neg short] at test
  rw [Nat.min_eq_left (Nat.le_of_not_lt short)] at ram
  have exit := started ready ram (by decide) test
  exact .done (h.doneFrom kept (exit.then_tail verifier_image (by decide) (grow.exit rv b)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.CopyMatch
