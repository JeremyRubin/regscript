import ExecSegmentChargeInit

/-! The count guard rejects more than 64 selectors before any load.
  A short balance takes the same unchanged failure return. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc start fuel n : Nat} {work : Work}

theorem ChargeCode.enter (code : ChargeCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+13) (put v 2 (base v)) m)
    (frame : Frame domain v (put v 2 (base v)) pc m) (data : PolicyOp.VerifyMachine domain v m work)
    (room : v 12+24 < 2^64) (above : v 2 ≤ v 13) (below : v 13+8 ≤ v 10) :
    if 64 < v 14 ∨ work.remaining.toNat < VM.units (v 14) then
      PolicyOp.Answer text domain s v pc m false
    else if v 14 = 0 then PolicyOp.Answer text domain s v pc (storeLE m 8 (v 13) 0) true
    else
      let a := receipt v m (bodyCost work (VM.units (v 14)))
      ∃ n t, Live domain v t pc a 0 0 ∧ Link.AtPC text domain s n (start+40) t a := by
  let r := put v 2 (base v)
  let w := capped rv r
  have cappedFrame : Frame domain v w pc m := (frame.put 20 _ (by decide)).put 11 _ (by decide)
  have cap := code.cap rv r
  dsimp only at cap
  rw [show capped rv r 11 = 64 from rfl, show r 14 = v 14 from rfl] at cap
  by_cases large : 64 < v 14
  · rw [if_pos large] at cap
    rw [if_pos (.inl large)]
    exact cappedFrame.abort layout image (hit.then_tail image (by decide) cap)
  have small := Nat.le_of_not_gt large
  rw [if_neg large] at cap
  have next : Link.AtPC text domain s (fuel+3) (start+16) w m :=
    hit.then_tail image (by decide) cap
  let t := balance rv w work.remaining.toNat
  have held : Frame domain v t pc m := by
    unfold t balance
    iterate 5 refine Frame.put ?_ _ _ (by decide)
    exact cappedFrame
  have price : t 11 = VM.units (v 14) := entryPrice small
  have left : t 10 = rv.signed 32 work.remaining.toNat := rfl
  have step : Link.AtPC text domain s (fuel+3+6)
      (if VM.units (v 14) ≤ work.remaining.toNat then start+22 else start+127) t m := by
    have := data.room
    apply next.then_segment image (by decide)
    rw [code.price, show w 10 = v 10 from rfl,
      show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.left ?_
    dsimp only
    simp only [show balance rv w work.remaining.toNat 10 = _ from left,
      show balance rv w work.remaining.toNat 11 = _ from price, ← Nat.not_le, canPay work.remaining small, ite_not]
    split <;> exact .tail _ _ _ _
  by_cases short : work.remaining.toNat < VM.units (v 14)
  · rw [if_neg (Nat.not_le_of_lt short)] at step
    rw [if_pos (.inr short)]
    exact held.abort layout image step
  have enough := Nat.le_of_not_gt short
  rw [if_pos enough] at step
  rw [if_neg (not_or.mpr ⟨large, short⟩)]
  exact code.funded layout image step held data
    (Nat.mod_eq_of_lt (frame.stack.fits 10)) rfl (Nat.mod_eq_of_lt (frame.stack.fits 14))
    rfl (Nat.mod_eq_of_lt (frame.stack.fits 11)) left price enough room above below

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
