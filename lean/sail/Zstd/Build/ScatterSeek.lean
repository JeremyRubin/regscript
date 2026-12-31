import Zstd.Build.ScatterState

/-! The walk fuel counts masked additions. The linked do-while performs
    exactly three instructions per addition. A skipped tail position
    consumes one unit without consuming a symbol. -/
namespace RegScript.RV64.SailProof.ZstdOp.Build

open Verifier ZstdFse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {domain : Nat → Prop} {w t : Registers} {log high symbol fuel : Nat}
  {s : Cpu} {m : RAM} {freq : List Int} {cap left : Nat} {slots : List Nat}

private theorem movePos (h : Frame domain w log freq) {p : Nat} (inside : p < 2^log) :
    rv.mask (rv.addWord (ZstdFse.step log) p) (2^log-1) = advance log p ∧ advance log p < 2^log := by
  have := h.limit
  have limit : ZstdFse.step log < 1024 := by
    simp only [ZstdFse.step, ZstdFse.size, Nat.shiftRight_eq_div_pow]
    omega
  constructor
  · change addw (ZstdFse.step log) p &&& (2^log-1) = _
    rw [addw, Nat.mod_eq_of_lt (by omega), sx, if_pos (by omega), Nat.add_comm]
    rfl
  · rw [advance, ZstdFse.size, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem ScatterState.seek (reg : ScatterState w t log high symbol)
    (hit : Link.AtPC text domain s fuel (ZstdPC.buildFse+47) t m) (h : Frame domain w log freq)
    (inside : t 17 < 2^log)
    (order : walk log high (advance log (t 17)) left cap = some slots) :
    ∃ k u rem, k + 3*rem ≤ 3*(cap+1) ∧
      Link.AtPC text domain s (fuel+k) (ZstdPC.buildFse+50) u m ∧
      ScatterState w u log high symbol ∧ u 7 = t 7 ∧ u 28 = t 28 ∧
      u 17 < high ∧ walk log high (u 17) left rem = some slots := by
  induction cap using Nat.strongRecOn generalizing t fuel with
  | ind cap ih =>
    let p := advance log (t 17)
    let r := put (put t 17 (rv.addWord (ZstdFse.step log) (t 17))) 17 p
    have same : ScatterState w r log high symbol := by
      apply reg.keep
      intro i away
      simp at away
      simp only [r, put, away, ↓reduceIte]
    obtain ⟨eq,safe⟩ := movePos h inside
    have test := zstd_build_scatter.move rv t
    dsimp only at test
    rw [reg.stride, reg.mask, reg.bound, eq] at test
    by_cases below : p < high
    · rw [if_neg (Nat.not_le.mpr below)] at test
      exact ⟨3, r, cap, by omega, hit.then_tail verifier_image (by decide) test,
        same, rfl, rfl, below, order⟩
    rw [if_pos (Nat.le_of_not_gt below)] at test
    have more : Link.AtPC text domain s (fuel+3) (ZstdPC.buildFse+47) r m :=
      hit.then_tail verifier_image (by decide) test
    cases cap with
    | zero =>
      rw [walk, if_neg (fun stop => below stop.1)] at order
      cases order
    | succ n =>
      rw [walk, if_neg below] at order
      obtain ⟨k, u, rem, bound, next, rest⟩ := ih n (by omega) same more safe order
      exact ⟨3+k, u, rem, by omega, by rw [← Nat.add_assoc]; exact next, rest⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Build
