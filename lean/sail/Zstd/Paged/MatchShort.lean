import Zstd.Paged.MatchPair

/-! Choose the largest disjoint-copy lane that fits the fragment. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Verifier

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}
variable {dst src n k width step : Nat}


private theorem chooseLane.next {yes no : Nat} (step : chooseLane code ZstdPC.copy pc yes no width)
    (hit : Link.AtPC text domain s fuel (ZstdPC.copy+pc) t m) (len : t 8 = n)
    (small : width < 2^64) :
    Link.AtPC text domain s (fuel+2) (if n < width then ZstdPC.copy+no else ZstdPC.copy+yes)
      (put t 10 (rv.plus 0 width)) m := by
  have test := step rv t
  dsimp only at test
  have eq : put t 10 (rv.plus 0 width) 10 = width :=
    (Nat.mod_eq_of_lt (show 0+width < 2^64 by omega)).trans (Nat.zero_add width)
  rw [eq,len] at test
  split <;> split at test <;> first | contradiction | exact hit.then_tail verifier_image (by decide) test

private theorem CopyRegs.temp (regs : CopyRegs w t dst dist n) (x : Nat) :
    CopyRegs w (put t 10 x) dst dist n :=
  regs.keep (by intro i free; simp at free; exact if_neg free.1)

theorem Span.short (h : Span domain dst src dist n) (regs : CopyRegs w t dst dist n)
    (source : t 21 = src) (apart : n ≤ dist) (before : t 25 = n-2)
    (lo : 2 ≤ n) (hi : n ≤ 64) (hit : Link.AtPC text domain s fuel (ZstdPC.copy+119) t m) :
    Link.ThroughMemory text domain (Done domain w (period m dst src dist n)) s := by
  have test := pairCode.w32.next hit regs.n (by decide)
  have a := regs.temp (rv.plus 0 32)
  by_cases wide : n < 32
  case neg =>
    rw [if_neg wide] at test
    exact copyPair h a source apart before .w32 (Nat.le_of_not_lt wide) hi test
  rw [if_pos wide] at test
  have test16 := pairCode.w16.next test a.n (by decide)
  have b := a.temp (rv.plus 0 16)
  by_cases medium : n < 16
  case neg =>
    rw [if_neg medium] at test16
    exact copyPair h b source apart before .w16 (Nat.le_of_not_lt medium) (show n ≤ 32 by omega) test16
  rw [if_pos medium] at test16
  have test8 := pairCode.w8.next test16 b.n (by decide)
  have c := b.temp (rv.plus 0 8)
  by_cases small : n < 8
  case neg =>
    rw [if_neg small] at test8
    exact copyPair h c source apart before .w8 (Nat.le_of_not_lt small) (show n ≤ 16 by omega) test8
  rw [if_pos small] at test8
  have test4 := pairCode.w4.next test8 c.n (by decide)
  have d := c.temp (rv.plus 0 4)
  by_cases tiny : n < 4
  · rw [if_pos tiny] at test4
    exact copyPair h d source apart before .w2 lo (show n ≤ 4 by omega) test4
  rw [if_neg tiny] at test4
  exact copyPair h d source apart before .w4 (Nat.le_of_not_lt tiny) (show n ≤ 8 by omega) test4


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
