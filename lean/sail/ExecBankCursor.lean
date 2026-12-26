import ExecBankCursorEnter
import ExecBankCursorCommit

/-! Both addressing modes join at the live-count check before committing the age. -/
namespace RegScript.RV64.SailProof.BankOp.Cursor

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start pc fuel pool bank age pos id count prev selector n table len value : Nat}

open ReleaseBatch

theorem Code.run (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start v m)
    (args : Input domain v pc m selector n table len id prev count) :
    Result text domain s v pc (v 13) (v 14) (Cursor.position table selector)
      id m (resolved selector prev n count) := by
  obtain ⟨w, frame, data, ok, poolEq, sel, arg, bankEq, ageEq, byte, index, startAt⟩ :=
    code.enter image hit args
  let t := put w 11 (rv.mask (w 11) 1)
  have ready : Ready v t pc (v 14) (v 10) selector id :=
    ⟨frame.put 11 _ (by decide), ageEq, poolEq, index, byte, ok⟩
  have odd : t 11 = selector%2 := by
    change rv.mask (w 11) 1 = _
    rw [sel]
    exact Nat.and_two_pow_sub_one_eq_mod selector 1
  have test := code.parity rv w
  dsimp only at test
  by_cases relative : selector%2 = 1
  · rw [if_pos (by rw [show put w 11 (rv.mask (w 11) 1) 11 = _ from odd]; omega)] at test
    obtain ⟨r, live, sum, finish⟩ := code.advance image
      (startAt.then_tail image (by decide) test) ready data args.pointer arg args.number args.previous
    by_cases neg : nextAge prev n < 0
    · rw [if_pos neg] at finish
      simp only [resolved, target, if_pos relative, if_neg (show ¬(0 ≤ nextAge prev n ∧
        (nextAge prev n).toNat < count) by omega)]
      exact data.abort live.toFrame code image finish
    have valid : 0 ≤ nextAge prev n := by omega
    rw [if_neg neg] at finish
    simp only [resolved, target, if_pos relative, valid, true_and]
    exact code.bounded image finish live data args.pointer (sum valid) args.live
  rw [if_neg (by rw [show put w 11 (rv.mask (w 11) 1) 11 = _ from odd]; omega)] at test
  have jump := (startAt.then_tail image (by decide) test).then_tail image (by decide) (code.absolute rv t)
  have clear : rv.right (rv.left (t 12) 32) 32 = n := by
    rw [show t 12 = rv.signed 32 n from arg]; exact unsigned args.number
  simp only [resolved, target, if_neg relative, Int.natCast_nonneg, true_and, Int.toNat_natCast]
  exact code.bounded image jump
    ⟨(ready.toFrame.put 11 _ (by decide)).put 11 _ (by decide), ageEq, poolEq, index, byte, ok⟩
    data args.pointer clear args.live

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Cursor
