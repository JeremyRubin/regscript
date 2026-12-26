import InputAuthCode
import InputAuthMemory

/-! For the declared leaf, the limit test compares the sign-extended
  tick word as unsigned. Values with the high bit set also fail the cap.
  The physical byte bound prevents the expansion calculation from wrapping. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w t caller : Registers} {pc base start fuel callback user wire bytes : Nat} {ticks : UInt32}

def limitedRegs (w : Registers) (ticks : UInt32) :=
  limitRegs rv w ticks.toNat

def checkedRegs (w : Registers) (ticks : UInt32) (bytes : Nat) :=
  expandRegs rv (limitedRegs w ticks) bytes

theorem Fixed.limited (fixed : Fixed base caller w) (ticks : UInt32) :
    Fixed base caller (limitedRegs w ticks) := by
  unfold limitedRegs limitRegs
  iterate 3 refine Fixed.write ?_ _ _ rfl
  exact fixed

theorem Fixed.checked (fixed : Fixed base caller w) (ticks : UInt32) (bytes : Nat) :
    Fixed base caller (checkedRegs w ticks bytes) := by
  exact ((fixed.limited ticks).write 12 bytes rfl).write 29 _ rfl

private theorem capTest (w : Registers) (ticks : UInt32) :
    limitedRegs w ticks 12 < limitedRegs w ticks 10 ↔ ¬ ticks.toNat ≤ 16000000 := by
  change 16000000 < sx 32 ticks.toNat ↔ _
  unfold sx
  split <;> omega

private theorem expansion (w : Registers) (ticks : UInt32) (bytes : Nat)
    (bound : w 29 ≤ 4000000) : checkedRegs w ticks bytes 29 = 16 * w 29 := by
  change (w 29 <<< 4) % 2^64 = _
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

theorem AuthCode.checkTicks (code : AuthCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+115) w m)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (args : AuthInput domain base w m callback user wire bytes ticks) :
    Link.AtPC text domain s (fuel+9)
      (if ticks.toNat ≤ 16000000 then start+124 else start+193)
      (limitedRegs w ticks) (authSpills m base w) := by
  have := stack.top
  have := stack.room
  have addr (n : Nat) (small : n ≤ 48) : rv.plus base n = base+n :=
    Nat.mod_eq_of_lt (by omega)
  have first : Link.AtPC text domain s (fuel+5) (start+120) w (authSpills m base w) := by
    apply hit.then_segment image (by decide)
    rw [code.pooled, fixed.sp, addr 48 (by decide), addr 16 (by decide), addr 40 (by decide),
      addr 32 (by decide), if_neg args.pool]
    iterate 4 refine Link.Reaches.store rfl ?_
    exact Link.Reaches.tail _ _ _ _
  have src : rv.plus (w 15) 0 = w 15 := Nat.mod_eq_of_lt (authWord hit 15 (by decide))
  apply first.then_segment image (k := 4) (by decide)
  rw [code.limit, src]
  refine Link.Reaches.load args.mapped (x := ticks.toNat) ?_ ?_
  · exact ((authSpills.keep (w := w)).read 4 (w 15) args.safe).trans args.balance
  dsimp only
  have test := capTest w ticks
  unfold limitedRegs at test
  by_cases cap : ticks.toNat ≤ 16000000
  · rw [if_neg (fun high => test.mp high cap), if_pos cap]
    exact Link.Reaches.tail _ _ _ _
  rw [if_pos (test.mpr cap), if_neg cap]
  exact Link.Reaches.tail _ _ _ _

theorem AuthCode.checkSize (code : AuthCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+124)
      (limitedRegs w ticks) (authSpills m base w))
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (args : AuthInput domain base w m callback user wire bytes ticks) :
    Link.AtPC text domain s (fuel+4) (if bytes ≤ 16 * w 29 then start+131 else start+128)
      (checkedRegs w ticks bytes) (countRAM m base w) := by
  have := stack.top
  have := stack.room
  apply hit.then_segment image (by decide)
  rw [code.expand, (fixed.limited ticks).sp,
    show rv.plus base 0 = base from Nat.mod_eq_of_lt (by omega),
    show rv.plus base 440 = base+440 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => stack.mapped k (by omega) (by omega))
    (((authSpills.keep (w := w)).read 8 (base+440) (by omega)).trans args.length) ?_
  refine Link.Reaches.store rfl ?_
  dsimp only
  have value := expansion w ticks bytes args.physical
  unfold checkedRegs at value
  rw [value]
  by_cases fits : bytes ≤ 16 * w 29
  · rw [if_pos fits, if_pos fits]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg fits, if_neg fits]
  exact Link.Reaches.tail _ _ _ _

theorem AuthCode.refuse (code : AuthCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+115) w m)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (args : AuthInput domain base w m callback user wire bytes ticks)
    (fail : ¬ (ticks.toNat ≤ 16000000 ∧ bytes ≤ 16 * w 29)) :
    ∃ n t a, Link.AtPC text domain s n (start+193) t a ∧
      Fixed base caller t ∧ AuthWrites base a m := by
  have first := code.checkTicks image hit stack fixed args
  by_cases cap : ticks.toNat ≤ 16000000
  · rw [if_pos cap] at first
    have next := code.checkSize image first stack fixed args
    rw [if_neg (fun fits => fail ⟨cap, fits⟩)] at next
    exact ⟨_, _, _, next.then_tail image (by decide) (code.reject rv _), fixed.checked ticks bytes,
      countRAM.keep⟩
  rw [if_neg cap] at first
  exact ⟨_, _, _, first, fixed.limited ticks, authSpills.keep⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
