import ExecJoinBitsReadCode

/-! Resolve both operand return checks before reading any length.
  A missing source can therefore reject without a descriptor. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc start fuel byte operand site highLen lowLen : Nat}

theorem ByteCaller.temp (active : ByteCaller domain v w pc m)
    (reg val : Nat) (ok : volatile reg = true ∨ reg = 1) :
    ByteCaller domain v (put w reg val) pc m := by
  rcases ok with live | rfl
  · have keep : Preserved w (put w reg val) := .put_reg _ _ _ live
    exact ⟨active.put reg val (.inl live), (keep 8 rfl).trans active.machine,
      (keep 9 rfl).trans active.dest, (keep 18 rfl).trans active.reader⟩
  exact ⟨active.put _ _ (by decide), active.machine, active.dest, active.reader⟩

theorem ByteCaller.failed (active : ByteCaller domain v w pc m)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+423) w m) (zero : w 10 = 0) :
    PolicyOp.Answer text domain s v pc m false := by
  obtain ⟨_, held, bit, done⟩ := active.finish layout image hit
  exact ⟨_, _, held, bit.trans zero, done⟩

namespace JoinRead

theorem second (code : JoinRead (loadLinked text 0) start byte operand)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+174) w m)
    (active : ByteCaller domain v w pc m) :
    if w 10 = 0 then PolicyOp.Answer text domain s v pc m false
    else ∃ u n, ByteCaller domain v u pc m ∧ u 1 = address (start+180) ∧ u 10 = v 10 ∧
      u 11 = v 11 ∧ u 12 = base v+16 ∧ Link.AtPC text domain s n operand u m := by
  have test := code.first w
  split
  · rename_i zero
    rw [if_pos zero] at test
    exact active.failed layout image (hit.then_tail image (by decide) test) zero
  rename_i ok
  rw [if_neg ok] at test
  have next := hit.then_tail image (by decide) test
  have args := next.then_tail image (by decide) (code.args rv w)
  have jump := args.then_tail image (by decide) (Replay.direct_call code.call _)
  refine ⟨_, _, ?_, rfl, ?_, ?_, ?_, jump⟩
  · iterate 4 refine ByteCaller.temp ?_ _ _ (by decide)
    exact active
  · change rv.plus (w 8) 0 = v 10
    rw [active.machine]
    exact Nat.mod_eq_of_lt (active.stack.fits 10)
  · change rv.plus (w 18) 0 = v 11
    rw [active.reader]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  change rv.plus (w 2) 16 = base v+16
  rw [active.sp]
  have := active.stack.fits 2
  have := active.stack.top
  exact Nat.mod_eq_of_lt (by omega)

theorem checked.step (code : checked (loadLinked text 0) site (start+423))
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel site w m)
    (active : ByteCaller domain v w pc m) :
    ∃ t, ByteCaller domain v t pc m ∧ t 10 = 0 ∧
      Link.AtPC text domain s (fuel+3) (if w 10 = 0 then start+423 else site+3) t m := by
  have fits : w 10 < 2^64 := by
    obtain ⟨_, _, ready, _⟩ := hit
    obtain ⟨x, value, _⟩ := ready.gprs 9
    change x.toNat = w 10 at value
    rw [← value]
    exact x.isLt
  let t := put (put w 11 (w 10)) 10 (rv.plus 0 0)
  have next := code rv w
  dsimp only at next
  rw [show rv.plus (w 10) 0 = w 10 from Nat.mod_eq_of_lt fits,
    show put (put w 11 (w 10)) 10 (rv.plus 0 0) 11 = w 10 from rfl] at next
  refine ⟨t, (active.temp 11 _ (by decide)).temp 10 _ (by decide), rfl, ?_⟩
  split
  · rename_i zero
    rw [if_pos zero] at next
    exact hit.then_tail image (by decide) next
  rename_i ok
  rw [if_neg ok] at next
  exact hit.then_tail image (by decide) next

theorem missing (code : JoinRead (loadLinked text 0) start byte operand)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+180) w m)
    (active : ByteCaller domain v w pc m) (zero : w 10 = 0) :
    PolicyOp.Answer text domain s v pc m false := by
  obtain ⟨_, held, bit, next⟩ := code.right.step image hit active
  rw [if_pos zero] at next
  exact held.failed layout image next bit

theorem lengths (code : JoinRead (loadLinked text 0) start byte operand)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+180) w m)
    (active : ByteCaller domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (high : readLE m 8 (base v+544) = highLen) (low : readLE m 8 (base v+24) = lowLen) :
    if w 10 = 0 ∨ 8 < highLen ∨ 8 < lowLen then PolicyOp.Answer text domain s v pc m false
    else ∃ u, ByteCaller domain v u pc m ∧ Link.AtPC text domain s (fuel+8) (start+188) u m := by
  obtain ⟨t, live, zero, next⟩ := code.right.step image hit active
  by_cases absent : w 10 = 0
  · rw [if_pos absent] at next
    rw [if_pos (Or.inl absent)]
    exact live.failed layout image next zero
  rw [if_neg absent] at next
  have := active.stack.top
  have := active.stack.fits 2
  let r := put (put t 12 highLen) 11 (rv.plus 0 8)
  have left : Link.AtPC text domain s (fuel+6)
      (if 8 < highLen then start+423 else start+186) r m := by
    apply next.then_segment image (k := 3) (by decide)
    rw [code.high, live.sp, show rv.plus (base v) 544 = base v+544 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) high ?_
    dsimp only
    rw [show put (put t 12 highLen) 11 (rv.plus 0 8) 11 = 8 from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  have held : ByteCaller domain v r pc m := (live.temp 12 _ (by decide)).temp 11 _ (by decide)
  by_cases long : 8 < highLen
  · rw [if_pos long] at left
    rw [if_pos (Or.inr (Or.inl long))]
    exact held.failed layout image left zero
  rw [if_neg long] at left
  have right : Link.AtPC text domain s (fuel+8)
      (if 8 < lowLen then start+423 else start+188) (put r 12 lowLen) m := by
    apply left.then_segment image (k := 2) (by decide)
    rw [code.low, held.sp, show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) low ?_
    dsimp only
    rw [show r 11 = 8 from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases large : 8 < lowLen
  · rw [if_pos large] at right
    rw [if_pos (Or.inr (Or.inr large))]
    exact (held.temp 12 _ (by decide)).failed layout image right zero
  rw [if_neg large] at right
  rw [if_neg (by omega)]
  exact ⟨_, held.temp 12 _ (by decide), right⟩

end JoinRead

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
