import Zstd.Paged.RouteSelect
import RegScript.RVSpills

/-! The slow arm emits literals (unless empty) before starting the
    paged match. Both failure edges skip the sequence countdown. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Route

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


open Verifier

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}


private theorem low (hit : Link.AtPC text domain s fuel pc w m) (i : Nat) (reg : 0 < i ∧ i < 32) :
    rv.plus (w i) 0 = w i := by
  obtain ⟨_,_,ready,_⟩ := hit
  obtain ⟨word,eq,_⟩ := ready.gprs ⟨i-1,by omega⟩
  change word.toNat = w (i-1+1) at eq
  rw [Nat.sub_add_cancel reg.1] at eq
  rw [← eq]
  exact Nat.mod_eq_of_lt word.isLt

theorem literals (hit : Link.AtPC text domain s fuel (ZstdPC.block+1195) w m)
    (room : w 2+96 < 2^64) :
    if w 22 = 0 then Link.AtPC text domain s (fuel+1) (ZstdPC.block+1203) w m
    else ∃ t, Restores w t ∧ t 1 = address (ZstdPC.block+1202) ∧ t 10 = w 18 ∧ t 11 = w 8 ∧
      t 12 = w 2+96 ∧ t 13 = w 22 ∧ Link.AtPC text domain s (fuel+7) ZstdPC.emit t m := by
  have check := zstd_paged_route.needed rv w
  split
  · rename_i zero
    rw [if_pos zero] at check
    exact hit.then_tail verifier_image (by decide) check
  rename_i nonzero
  rw [if_neg nonzero] at check
  have start := hit.then_tail verifier_image (by decide) check
  have args := start.then_tail verifier_image (by decide) (zstd_paged_route.literals rv w)
  have call := args.then_tail verifier_image (by decide) (Replay.direct_call zstd_paged_route.emit _)
  refine ⟨put (litArgs rv w) 1 (address (ZstdPC.block+1202)),?_,rfl,low hit 18 (by decide),low hit 8 (by decide),
    Nat.mod_eq_of_lt room,low hit 22 (by decide),call⟩
  intro i ne quiet
  simp [volatile] at quiet
  have free : i ∉ [1,10,11,12,13] := by simp; omega
  simp at free
  simp only [litArgs,put,free,↓reduceIte]

theorem afterLiterals (hit : Link.AtPC text domain s fuel (ZstdPC.block+1202) w m) :
    Link.AtPC text domain s (fuel+1) (if w 10 = 0 then ZstdPC.block+502 else ZstdPC.block+1203) w m := by
  have test := zstd_paged_route.afterLiterals rv w
  by_cases zero : w 10 = 0
  · rw [if_pos zero] at test ⊢
    exact hit.then_tail verifier_image (by decide) test
  rw [if_neg zero] at test ⊢
  exact hit.then_tail verifier_image (by decide) test

theorem matchCall (hit : Link.AtPC text domain s fuel (ZstdPC.block+1203) w m) :
    ∃ t, Restores w t ∧ t 1 = address (ZstdPC.block+1208) ∧ t 10 = w 8 ∧ t 11 = w 23 ∧ t 12 = w 21 ∧
      Link.AtPC text domain s (fuel+5) ZstdPC.copy t m := by
  have args := hit.then_tail verifier_image (by decide) (zstd_paged_route.copy rv w)
  have call := args.then_tail verifier_image (by decide) (Replay.direct_call zstd_paged_route.paged _)
  refine ⟨put (matchArgs rv w) 1 (address (ZstdPC.block+1208)),?_,rfl,low hit 8 (by decide),low hit 23 (by decide),low hit 21 (by decide),call⟩
  intro i ne quiet
  simp [volatile] at quiet
  have free : i ∉ [1,10,11,12] := by simp; omega
  simp at free
  simp only [matchArgs,put,free,↓reduceIte]

theorem afterMatch (hit : Link.AtPC text domain s fuel (ZstdPC.block+1208) w m) :
    if w 10 = 0 then Link.AtPC text domain s (fuel+2) (ZstdPC.block+502) w m
    else Link.AtPC text domain s (fuel+1) (ZstdPC.block+954) w m := by
  have test := zstd_paged_route.afterMatch rv w
  split
  · rename_i zero
    rw [if_neg (not_not_intro zero)] at test
    exact (hit.then_tail verifier_image (by decide) test).then_tail verifier_image (by decide)
      (zstd_paged_route.failure rv w)
  rename_i ok
  rw [if_pos ok] at test
  exact hit.then_tail verifier_image (by decide) test

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Route
