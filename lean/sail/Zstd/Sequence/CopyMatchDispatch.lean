import Zstd.Sequence.CopyMatchVerifier
import Zstd.Sequence.CopyMatchState

/-! The first unsigned comparison uses the sign-extended subtraction
length minus two, routing length one through the seed-only path. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.CopyMatch

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {w t : Registers} {m : RAM} {p d n fuel : Nat}

private theorem setupValues (op : Alu) (w : Registers) (saved : Nat) :
    let t := setup op w saved
    t 24 = op.plus (w 12) (op.right saved 32) ∧
    t 10 = op.minus (t 24) (op.right (op.left (w 23) 32) 32) ∧
    t 19 = op.addWord (w 21) (2^64-2) ∧
    ∀ i, i ∉ [10,19,24] → t i = w i := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro i free
  simp at free
  simp only [setup,put,free,↓reduceIte]

private theorem lengthTest (n delta : Nat) (pos : 0 < n) (small : n < 2^31)
    (minus : delta = 2^64-2) :
    (62 < rv.addWord n delta ↔ n < 2 ∨ 64 < n) ∧
    (2 ≤ n → rv.addWord n delta = n-2) := by
  change (62 < addw n delta ↔ _) ∧ (2 ≤ n → addw n delta = _)
  unfold addw sx
  split <;> omega

private theorem route {x : Nat} {r : Registers} {z : RAM}
    (test : 62 < x ↔ n < 2 ∨ 64 < n) :
    Link.Reaches domain
      (if 62 < x then .tail (address (ZstdPC.block+1391)) r else .tail (address (ZstdPC.block+1378)) r) z
      ⟨address (if n < 2 ∨ 64 < n then ZstdPC.block+1391 else ZstdPC.block+1378),r,z⟩ := by
  by_cases take : 62 < x
  · rw [if_pos take,if_pos (test.mp take)]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg take,if_neg (mt test.mpr take)]
  exact Link.Reaches.tail _ _ _ _

private theorem entryRun {v : Registers} (h : Input domain w p d n)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1368) w m)
    (count : readLE m 8 (w 2+32) = w 22 * 2^32)
    (eq : setup rv w (w 22 * 2^32) = v) (source : v 10 = p-d)
    (test : 62 < v 19 ↔ n < 2 ∨ 64 < n) :
    Link.AtPC text domain s (fuel+10)
      (if n < 2 ∨ 64 < n then ZstdPC.block+1391 else ZstdPC.block+1378) (put v 10 (rv.plus 0 62))
        (spilled m (w 2) p d) := by
  have := h.stack
  apply hit.then_segment verifier_image (by decide)
  rw [dispatch.entry,show rv.plus (w 2) 32 = w 2+32 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load h.slot count ?_
  dsimp only
  rw [eq]
  exact Link.Reaches.store source (route test)

private theorem startOfValues {v : Registers} (h : Input domain w p d n)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1368) w m)
    (count : readLE m 8 (w 2+32) = w 22 * 2^32)
    (run : setup rv w (w 22 * 2^32) = v)
    (dst : v 24 = rv.plus (w 12) (rv.right (w 22 * 2^32) 32))
    (src : v 10 = rv.minus (v 24) (rv.right (rv.left (w 23) 32) 32))
    (size : v 19 = rv.addWord (w 21) (2^64-2))
    (same : ∀ i, i ∉ [10,19,24] → v i = w i) :
    ∃ r, Active w r p ∧ r 23 = d ∧ (2 ≤ n → r 19 = n-2) ∧
      Link.AtPC text domain s (fuel+10)
        (if n < 2 ∨ 64 < n then ZstdPC.block+1391 else ZstdPC.block+1378) r (spilled m (w 2) p d) := by
  let r := put v 10 (rv.plus 0 62)
  have := h.total
  have := h.stack
  have := h.room
  have := h.backed
  have lit : rv.right (w 22 * 2^32) 32 = w 22 := by
    change (_ >>> _) = _
    rw [Nat.shiftRight_eq_div_pow]
    omega
  rw [lit,show rv.plus (w 12) (w 22) = p from (Nat.mod_eq_of_lt
    (show w 12+w 22 < 2^64 by have := h.base; omega)).trans h.base] at dst
  rw [dst,h.dist,CopyMatch.narrow d h.narrow] at src
  have behind : rv.minus p d = p-d := by
    change sub _ _ = _
    unfold sub
    omega
  rw [behind] at src
  rw [h.len] at size
  obtain ⟨test,exactSize⟩ := lengthTest n (2^64-2) h.nonempty (by omega) rfl
  refine ⟨r,⟨?_,dst⟩,(same 23 (by decide)).trans h.dist,fun ok => size.trans (exactSize ok),?_⟩
  · intro i _ quiet free
    have ne : i ≠ 10 := by simp [volatile] at quiet; omega
    exact (show r i = v i from if_neg ne).trans (same i (by simp at free; simp; omega))
  have ok : 62 < v 19 ↔ n < 2 ∨ 64 < n :=
    Iff.trans (iff_of_eq (congrArg (fun x => 62 < x) size)) test
  exact entryRun h hit count run src ok

theorem Input.start (h : Input domain w p d n)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1368) w m)
    (count : readLE m 8 (w 2+32) = w 22 * 2^32) :
    ∃ r, Active w r p ∧ r 23 = d ∧ (2 ≤ n → r 19 = n-2) ∧
      Link.AtPC text domain s (fuel+10)
        (if n < 2 ∨ 64 < n then ZstdPC.block+1391 else ZstdPC.block+1378) r (spilled m (w 2) p d) := by
  obtain ⟨dst,src,size,same⟩ := setupValues rv w (w 22 * 2^32)
  exact startOfValues h hit count rfl dst src size same

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.CopyMatch
