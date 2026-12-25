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
  limitRegs rv (leafRegs rv w) ticks.toNat

def checkedRegs (w : Registers) (ticks : UInt32) (bytes : Nat) :=
  expandRegs rv (limitedRegs w ticks) bytes

theorem Fixed.limited (fixed : Fixed base caller w) (ticks : UInt32) :
    Fixed base caller (limitedRegs w ticks) := by
  refine ⟨fixed.sp, ?_⟩
  intro i quiet ne free
  have temp : i ≠ 13 ∧ i ≠ 19 ∧ i ≠ 10 ∧ i ≠ 12 := by
    simp [slots] at free
    simp [volatile] at quiet
    omega
  simp only [limitedRegs, limitRegs, leafRegs, put, temp, ↓reduceIte]
  exact fixed.held i quiet ne free

theorem Fixed.checked (fixed : Fixed base caller w) (ticks : UInt32) (bytes : Nat) :
    Fixed base caller (checkedRegs w ticks bytes) := by
  refine ⟨fixed.sp, ?_⟩
  intro i quiet ne free
  have temp : i ≠ 10 ∧ i ≠ 21 := by simp [slots] at free; simp [volatile] at quiet; omega
  simp only [checkedRegs, expandRegs, put, temp, ↓reduceIte]
  exact (fixed.limited ticks).held i quiet ne free

private theorem capTest (w : Registers) (ticks : UInt32) :
    limitedRegs w ticks 12 < limitedRegs w ticks 10 ↔ ¬ ticks.toNat ≤ 16000000 := by
  change 16000000 < sx 32 ticks.toNat ↔ _
  unfold sx
  split <;> omega

private theorem expansion (w : Registers) (ticks : UInt32) (bytes : Nat)
    (bound : w 8 ≤ 4000000) : checkedRegs w ticks bytes 10 = 16 * w 8 := by
  change (w 8 <<< 4) % 2^64 = _
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

theorem AuthCode.checkTicks (code : AuthCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+127) w m)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (args : AuthInput domain base w m callback user wire bytes ticks) :
    Link.AtPC text domain s (fuel+11)
      (if ticks.toNat ≤ 16000000 then start+138 else start+261)
      (limitedRegs w ticks) (authSpills m base w) := by
  have pooled := code.pooled rv w
  rw [if_neg args.pool] at pooled
  have next := hit.then_tail image (by decide) pooled
  have tag := code.declared rv w
  dsimp only at tag
  have eq : w 9 = leafRegs rv w 13 := args.declared
  rw [if_neg (show ¬ (w 9 ≠ leafRegs rv w 13) from fun ne => ne eq)] at tag
  have leaf := next.then_tail image (by decide) tag
  have := stack.top
  have := stack.room
  have addr (n : Nat) (small : n ≤ 32) : rv.plus (leafRegs rv w 2) n = base+n := by
    change rv.plus (w 2) n = _
    rw [fixed.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have src : rv.plus (leafRegs rv w 15) 0 = w 15 := Nat.mod_eq_of_lt (authWord hit 15 (by decide))
  apply leaf.then_segment image (k := 8) (by decide)
  rw [code.limit, addr 32 (by decide), addr 16 (by decide), addr 24 (by decide), src]
  iterate 3 refine Link.Reaches.store rfl ?_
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
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+138)
      (limitedRegs w ticks) (authSpills m base w))
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (args : AuthInput domain base w m callback user wire bytes ticks) :
    Link.AtPC text domain s (fuel+3) (if bytes ≤ 16 * w 8 then start+147 else start+141)
      (checkedRegs w ticks bytes) (authSpills m base w) := by
  have := stack.top
  have := stack.room
  apply hit.then_segment image (by decide)
  rw [code.expand, (fixed.limited ticks).sp,
    show rv.plus base 432 = base+432 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => stack.mapped k (by omega) (by omega))
    (((authSpills.keep (w := w)).read 8 (base+432) (by omega)).trans args.length) ?_
  dsimp only
  have value := expansion w ticks bytes args.physical
  unfold checkedRegs at value
  rw [value]
  by_cases fits : bytes ≤ 16 * w 8
  · rw [if_pos fits, if_pos fits]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg fits, if_neg fits]
  exact Link.Reaches.tail _ _ _ _

theorem AuthCode.refuse (code : AuthCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+127) w m)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (args : AuthInput domain base w m callback user wire bytes ticks)
    (fail : ¬ (ticks.toNat ≤ 16000000 ∧ bytes ≤ 16 * w 8)) :
    ∃ n t, Link.AtPC text domain s n (start+261) t (authSpills m base w) ∧
      Fixed base caller t := by
  have first := code.checkTicks image hit stack fixed args
  by_cases cap : ticks.toNat ≤ 16000000
  · rw [if_pos cap] at first
    have next := code.checkSize image first stack fixed args
    rw [if_neg (fun fits => fail ⟨cap, fits⟩)] at next
    exact ⟨_, _, next.then_tail image (by decide) (code.reject rv _), fixed.checked ticks bytes⟩
  rw [if_neg cap] at first
  exact ⟨_, _, first, fixed.limited ticks⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
