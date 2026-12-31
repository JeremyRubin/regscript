import ExecJoinBitsShiftFit
import ExecDigitsChargeCheck
import ExecPolicySizeTail

/-! A shift by 64 skips the RV64 shift instructions and accepts only
  a zero high word. Both paths pass the mathematical result and the
  requested byte width to the same writer. -/
namespace RegScript.RV64.SailProof.BaseOp.JoinBitsShift

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w u : Registers} {s : Cpu} {m r : RAM}
  {text : List Nat} {pc start word byte fuel a b shift : Nat} {width : UInt8} {ok : Bool}

private theorem combined (code : JoinBitsShift (loadLinked text 0) start word)
    (byteCode : ByteCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+477) w m)
    (active : ByteCaller domain v w pc m) (amount : w 11 = shift) (high : w 13 = a)
    (low : w 12 = b) (small : shift ≤ 64) (right : b < 2^64) :
    if b < 2^shift ∧ a*2^shift+b < 2^64 then
      ∃ u n, ByteCaller domain v u pc m ∧ u 12 = a*2^shift+b ∧
        Link.AtPC text domain s n (start+489) u m
    else PolicyOp.Answer text domain s v pc m false := by
  let t := put w 10 64
  have held : ByteCaller domain v t pc m :=
    ⟨active.toFrame.put 10 _ (by decide), active.machine, active.dest, active.reader⟩
  have branch := code.amount w
  rw [amount] at branch
  by_cases full : shift = 64
  · rw [if_neg (fun ne => ne full)] at branch
    have next := hit.then_tail image (by decide) branch
    have test := code.full t
    rw [show t 13 = a from high] at test
    rw [full]
    by_cases zero : a = 0
    · rw [if_neg (fun ne => ne zero)] at test
      rw [zero, Nat.zero_mul, Nat.zero_add, if_pos ⟨right, right⟩]
      have accepted := next.then_tail image (by decide) test
      exact ⟨t, _, held, low, accepted.then_tail image (by decide) (code.skip _)⟩
    rw [if_pos zero] at test
    rw [if_neg (by omega)]
    exact DigitsCharge.reject byteCode layout image (next.then_tail image (by decide) test)
      held.toFrame
  rw [if_pos full] at branch
  exact code.shifted layout image (hit.then_tail image (by decide) branch) held amount high low
    (by omega)

theorem run (code : JoinBitsShift (loadLinked text 0) start word)
    (byteCode : ByteCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+477) w m)
    (active : ByteCaller domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (amount : w 11 = shift) (high : w 13 = a) (low : w 12 = b)
    (small : shift ≤ 64) (_left : a < 2^64) (right : b < 2^64)
    (size : readLE m 1 (base v+1583) = width.toNat) :
    if b < 2^shift ∧ a*2^shift+b < 2^64 then
      ∃ u n, ByteCaller domain v u pc m ∧ (∀ i, u i < 2^64) ∧ u 1 = address (start+495) ∧
        u 10 = v 10 ∧ u 11 = v 13 ∧ u 12 = a*2^shift+b ∧ u 13 = width.toNat ∧ u 14 = 0 ∧
        Link.AtPC text domain s n word u m
    else PolicyOp.Answer text domain s v pc m false := by
  have result := code.combined byteCode layout image hit active amount high low small right
  split
  · rename_i valid
    rw [if_pos valid] at result
    obtain ⟨t, n, caller, value, next⟩ := result
    have := caller.stack.top
    have := caller.stack.fits 2
    let prepared := put (put (put (put t 13 width.toNat) 10 (v 10)) 11 (v 13)) 14 0
    have args : Link.AtPC text domain s (n+4) (start+493) prepared m := by
      apply next.then_segment image (by decide)
      rw [code.args, caller.sp, caller.machine, caller.dest,
        show rv.plus (base v) 1583 = base v+1583 from Nat.mod_eq_of_lt (by omega),
        show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt (caller.stack.fits _),
        show rv.plus (v 13) 0 = v 13 from Nat.mod_eq_of_lt (caller.stack.fits _)]
      exact Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega))
        size (Link.Reaches.tail _ _ _ _)
    let out := put prepared 1 (address (start+495))
    have call := args.then_tail image (by decide) (Replay.direct_call code.call _)
    have held : Frame domain v out pc m := by
      unfold out prepared
      iterate 5 refine Frame.put ?_ _ _ (by decide)
      exact caller.toFrame
    refine ⟨out, _, ⟨held, caller.machine, caller.dest, caller.reader⟩,
      PolicyOp.Size.AtWord.fits call held.stack.fits ?_, rfl, rfl, rfl, value, rfl, rfl, call⟩
    intro i outside
    exact held.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)
  rename_i invalid
  rw [if_neg invalid] at result
  exact result

theorem finish (code : JoinBitsShift (loadLinked text 0) start word)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (active : ByteCaller domain v u pc m)
    (result : PolicyOp.Answer text domain s u (start+495) r ok)
    (same : ∀ i, u 2 ≤ i → i < v 2 → r i = m i) :
    PolicyOp.Answer text domain s v pc r ok := by
  obtain ⟨_, t, kept, status, hit⟩ := result
  have frame := active.toFrame.keep kept (a := r) (fun i lo hi => same i (by rw [active.sp]; omega) hi)
  obtain ⟨_, saved, bit, done⟩ :=
    frame.finish layout image (hit.then_tail image (by decide) (code.resume t))
  exact ⟨_, _, saved, bit.trans status, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.JoinBitsShift
