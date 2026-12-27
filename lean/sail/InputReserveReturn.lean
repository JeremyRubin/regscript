import InputReserveSetup

/-! Reservation failure returns without finalization. Success reloads
  the decoded length and the signed tick word before the shared debit. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {w r : Registers}
  {pc base fuel wire bytes : Nat} {ticks : UInt32}

theorem refusedReservation
    (hit : Link.AtPC text domain s fuel (inputBase+180) w m)
    (stack : Stack domain base (standaloneArgs r) pc m)
    (fixed : Fixed base (standaloneArgs r) w) (failed : w 10 = 0) :
    ∃ u, Preserved r u ∧ u 10 = 0 ∧ Link.AtPC text domain s (fuel+7) pc u m := by
  have step := input_reserve.test rv w
  rw [if_pos failed] at step
  have next := hit.then_tail verifier_image (by decide) step
  obtain ⟨u, same, bit, exit⟩ :=
    input_debit.rejectRun input_return verifier_image next stack fixed
  exact ⟨u, directPreserved same, bit, exit⟩

theorem paidReservation
    (hit : Link.AtPC text domain s fuel (inputBase+180) w m)
    (stack : Stack domain base (standaloneArgs r) pc m)
    (fixed : Fixed base (standaloneArgs r) w) (paid : w 10 = 1)
    (size : readLE m 8 (base+440) = bytes)
    (balance : readLE m 4 (base+100) = ticks.toNat) :
    ∃ t, Link.AtPC text domain s (fuel+4) (inputBase+184) t (storeLE m 8 (base+24) bytes) ∧
      Fixed base (standaloneArgs r) t ∧ t 10 = rv.signed 32 ticks.toNat := by
  have step := input_reserve.test rv w
  rw [if_neg (by omega)] at step
  have next := hit.then_tail verifier_image (by decide) step
  have live := (fixed.write 10 bytes rfl).write 10 (rv.signed 32 ticks.toNat) rfl
  have := stack.top
  have := stack.room
  have addr (n : Nat) (small : n ≤ 440) : rv.plus base n = base+n :=
    Nat.mod_eq_of_lt (by omega)
  refine ⟨_, ?_, live, rfl⟩
  apply next.then_segment verifier_image (k := 3) (by decide)
  have code : ReserveCode (loadLinked text 0) inputBase 48 := input_reserve
  rw [code.load, fixed.sp, addr 440 (by decide), addr 24 (by decide), addr 100 (by decide)]
  refine Link.Reaches.load (fun k lo hi => stack.mapped k (by omega) (by omega)) size ?_
  refine Link.Reaches.store rfl ?_
  exact Link.Reaches.load (fun k lo hi => stack.mapped k (by omega) (by omega))
    ((read_disjoint _ _ _ _ _ _ (by omega)).trans balance) (Link.Reaches.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
