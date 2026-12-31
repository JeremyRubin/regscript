import Zstd.Sequence.CopyMatchDispatch

/-! Select an equal-width pair covering both ends of the match.
The 32-byte arm includes the boundary length 64. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.CopyMatch

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {domain : Nat → Prop} {s : Cpu} {w t : Registers} {m : RAM}
  {p d n fuel pc width yes no : Nat}

private theorem Active.temp (active : Active w t p) (x : Nat) : Active w (put t 10 x) p :=
  active.update (by intro i free; simp at free; exact if_neg free.1)

private theorem testWidth.next (step : testWidth (loadLinked text 0) ZstdPC.block pc width yes no)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+pc) t m) (len : t 21 = n)
    (small : width < 2^64) :
    Link.AtPC text domain s (fuel+2) (if n < width then ZstdPC.block+no else ZstdPC.block+yes)
      (put t 10 (rv.plus 0 width)) m := by
  have test := step rv t
  dsimp only at test
  have eq : put t 10 (rv.plus 0 width) 10 = width :=
    (Nat.mod_eq_of_lt (show 0+width < 2^64 by omega)).trans (Nat.zero_add width)
  rw [eq,len] at test
  split <;> split at test <;> first | contradiction | exact hit.then_tail verifier_image (by decide) test

theorem Input.select (h : Input domain w p d n) (active : Active w t p)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1379) t m)
    (remaining : t 19 = n-2) (lo : 2 ≤ n) (hi : n ≤ 64) :
    ∃ lane : Pair, ∃ k r, lane.width ≤ n ∧ n ≤ 2*lane.width ∧ Active w r p ∧ r 19 = n-2 ∧
      Link.AtPC text domain s k (ZstdPC.block+lane.pc) r m := by
  have test := dispatch.wide rv t
  dsimp only at test
  rw [active.len,h.len,show put t 10 (rv.plus 0 32) 10 = 32 from rfl] at test
  have a := active.temp (rv.plus 0 32)
  by_cases wide : n ≥ 32
  · rw [if_pos wide] at test
    exact ⟨.lane32,_,_,wide,hi,a,remaining,hit.then_tail verifier_image (by decide) test⟩
  rw [if_neg wide] at test
  have check := dispatch.next16.next (hit.then_tail verifier_image (by decide) test)
    (a.len.trans h.len) (by decide)
  have b := a.temp (rv.plus 0 16)
  by_cases narrow : n < 16
  · rw [if_pos narrow] at check
    have test8 := dispatch.next8.next check (b.len.trans h.len) (by decide)
    have c := b.temp (rv.plus 0 8)
    by_cases short : n < 8
    · rw [if_pos short] at test8
      have test4 := dispatch.next4.next test8 (c.len.trans h.len) (by decide)
      have e := c.temp (rv.plus 0 4)
      by_cases tiny : n < 4
      · rw [if_pos tiny] at test4
        exact ⟨.lane2,_,_,lo,show n ≤ 4 by omega,e,remaining,test4⟩
      rw [if_neg tiny] at test4
      exact ⟨.lane4,_,_,Nat.le_of_not_lt tiny,show n ≤ 8 by omega,e,remaining,test4⟩
    rw [if_neg short] at test8
    exact ⟨.lane8,_,_,Nat.le_of_not_lt short,show n ≤ 16 by omega,c,remaining,test8⟩
  rw [if_neg narrow] at check
  exact ⟨.lane16,_,_,Nat.le_of_not_lt narrow,show n ≤ 32 by omega,b,remaining,check⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.CopyMatch
