import ExecBaseCaller
import ExecJoinBitsReadCode

/-! Resolve both operand return checks before reading any length.
  A missing source can therefore reject without a descriptor. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc start fuel byte source highLen lowLen : Nat}

namespace JoinRead

private theorem failed (active : Writer domain v w pc m)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+739) w m) (zero : w 10 = 0) :
    PolicyOp.Answer text domain s v pc m false := by
  obtain ⟨_, saved, bit, done⟩ := active.finish layout image hit
  exact ⟨_, _, saved, bit.trans zero, done⟩

theorem missingLeft (code : JoinRead (loadLinked text 0) start byte source)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+159) w m)
    (active : Writer domain v w pc m) (zero : w 10 = 0) :
    PolicyOp.Answer text domain s v pc m false := by
  have test := code.leftOK w
  rw [if_pos zero] at test
  exact failed active layout image (hit.then_tail image (by decide) test) zero

theorem missingRight (code : JoinRead (loadLinked text 0) start byte source)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+166) w m)
    (active : Writer domain v w pc m) (zero : w 10 = 0) :
    PolicyOp.Answer text domain s v pc m false := by
  have test := code.rightOK rv w
  rw [zero] at test
  dsimp only at test
  rw [if_pos (by rfl)] at test
  exact failed ⟨(active.put 11 _ (by decide)).put 10 _ (by decide), active.machine, active.dest⟩
    layout image (hit.then_tail image (by decide) test) rfl

theorem lengths {l r shift : UInt8} (code : JoinRead (loadLinked text 0) start byte source)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+166) w m)
    (active : Writer domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (fields : JoinFields w l r shift) (one : w 10 = 1)
    (high : readLE m 8 (base v+536) = highLen) (low : readLE m 8 (base v+16) = lowLen) :
    if 8 < highLen ∨ 8 < lowLen then PolicyOp.Answer text domain s v pc m false
    else ∃ u, Writer domain v u pc m ∧ JoinFields u l r shift ∧ u 12 = highLen ∧
      u 13 = lowLen ∧ Link.AtPC text domain s (fuel+8) (start+174) u m := by
  let t := put (put w 11 1) 10 0
  have live : Writer domain v t pc m :=
    ⟨(active.put 11 _ (by decide)).put 10 _ (by decide), active.machine, active.dest⟩
  have test := code.rightOK rv w
  rw [one] at test
  dsimp only at test
  rw [if_neg (by change ¬1 = 0; decide)] at test
  have next : Link.AtPC text domain s (fuel+3) (start+169) t m :=
    hit.then_tail image (by decide) test
  have := active.stack.top
  have := active.stack.fits 2
  let z := put (put t 12 highLen) 11 (rv.plus 0 8)
  have left : Link.AtPC text domain s (fuel+6)
      (if 8 < highLen then start+739 else start+172) z m := by
    apply next.then_segment image (k := 3) (by decide)
    rw [code.high, live.sp, show rv.plus (base v) 536 = base v+536 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) high ?_
    dsimp only
    rw [show put (put t 12 highLen) 11 (rv.plus 0 8) 11 = 8 from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  have held : Writer domain v z pc m :=
    ⟨(live.put 12 _ (by decide)).put 11 _ (by decide), live.machine, live.dest⟩
  by_cases long : 8 < highLen
  · rw [if_pos long] at left
    rw [if_pos (Or.inl long)]
    exact failed held layout image left rfl
  rw [if_neg long] at left
  have right : Link.AtPC text domain s (fuel+8)
      (if 8 < lowLen then start+739 else start+174) (put z 13 lowLen) m := by
    apply left.then_segment image (k := 2) (by decide)
    rw [code.low, held.sp, show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) low ?_
    dsimp only
    rw [show z 11 = 8 from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  have out : Writer domain v (put z 13 lowLen) pc m :=
    ⟨held.put 13 _ (by decide), held.machine, held.dest⟩
  by_cases large : 8 < lowLen
  · rw [if_pos large] at right
    rw [if_pos (Or.inr large)]
    exact failed out layout image right rfl
  rw [if_neg large] at right
  rw [if_neg (by omega)]
  exact ⟨_, out, ⟨fields.raw, fields.high, fields.low⟩, rfl, rfl, right⟩

end JoinRead

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
