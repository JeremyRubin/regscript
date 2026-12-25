import ZstdSequenceCount

/-! The nonzero count check compiles to an unsigned comparison of
  count minus one with floor(room/3). The subtraction wraps for zero.
  The compiler multiplies both operands shifted left by 32, takes
  MULHU and shifts right by another 33. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def matchRoom (w : Registers) (m : RAM) := w 14-literalCount w m

def modeByte (w : Registers) (m : RAM) := readLE m 1 (w 11+modeIndex w m)

structure HasModes (w : Registers) (m : RAM) (t : Registers) : Prop extends Fixed w t where
  state : t 10 = w 10
  out : t 13 = w 13
  room : t 27 = matchRoom w m
  modes : t 20 = w 11+modeIndex w m
  left : t 18 = w 12-modeIndex w m
  count : t 26 = sequenceCount w m

variable {domain : Nat → Prop} {text : List Nat} {s : Cpu} {w t : Registers}
  {m : RAM} {start table fuel : Nat}

private theorem thirds (x : Nat) (small : x ≤ 131072) :
    rv.right (rv.mulHigh (rv.left x 32)
      (rv.left (rv.plus 0xffffffffaaaab000 (2^64-0x555)) 32)) 33 = x/3 := by
  rw [show rv.left (rv.plus 0xffffffffaaaab000 (2^64-0x555)) 32 = 0xaaaaaaab00000000 from rfl]
  change mulhu (slli x 32) _ >>> 33 = _
  rw [Nat.shiftRight_eq_div_pow, mulhu, slli, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem space {x y : Nat} (within : y ≤ x) (small : x ≤ 131072) :
    rv.subWord x y = x-y := by
  change subw x y = _
  rw [subw, sx, if_pos (by omega)]
  omega

private theorem countTest (n room : Nat) (small : n < 98048) (bound : room ≤ 131072) :
    rv.plus n (2^64-1) ≥ room/3 ↔ n = 0 ∨ room/3 < n := by
  change (n+(2^64-1))%2^64 ≥ _ ↔ _
  omega

private theorem roomValues (op : Alu) (t : Registers) :
    countRoom op t 12 = op.plus (t 26) (2^64-1) ∧
    countRoom op t 11 = op.right (op.mulHigh (op.left (op.subWord (t 14) (t 15)) 32)
      (op.left (op.plus 0xffffffffaaaab000 (2^64-0x555)) 32)) 33 ∧
    countRoom op t 27 = op.subWord (t 14) (t 15) := ⟨rfl, rfl, rfl⟩

private theorem checked (regs : Counted w m t) (limit : literalCount w m ≤ w 14)
    (small : w 14 ≤ 131072) :
    HasModes w m (countRoom rv t) ∧
    (countRoom rv t 12 ≥ countRoom rv t 11 ↔
      sequenceCount w m = 0 ∨ matchRoom w m/3 < sequenceCount w m) := by
  have room : rv.subWord (t 14) (t 15) = matchRoom w m := by
    rw [regs.limit, regs.literals]
    exact space limit small
  have bound : matchRoom w m ≤ 131072 := by unfold matchRoom; omega
  have kept : Fixed w (countRoom rv t) := by
    refine ⟨regs.stack, ?_⟩
    intro i q ne free
    have other : i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 27 := by
      simp [volatile] at q
      simp [slots] at free
      omega
    simp only [countRoom, put, other, ↓reduceIte]
    exact regs.kept i q ne free
  obtain ⟨x, y, space⟩ := roomValues rv t
  refine ⟨⟨kept, regs.state, regs.out, space.trans room, regs.modes, regs.left, regs.count⟩, ?_⟩
  rw [x, y, regs.count, room, thirds _ bound, countTest _ _ (sequenceCount.bound w m) bound]

theorem CountCode.check (code : CountCode (loadLinked text 0) start table)
    (image : Link.Image text) (regs : Counted w m t) (limit : literalCount w m ≤ w 14)
    (small : w 14 ≤ 131072)
    (hit : Link.AtPC text domain s fuel (start+139) t (prepared w m)) :
    let r := countRoom rv t
    HasModes w m r ∧ Link.AtPC text domain s (fuel+10)
      (if sequenceCount w m = 0 ∨ matchRoom w m/3 < sequenceCount w m ∨ w 12 ≤ modeIndex w m
       then start+502 else start+149) r (prepared w m) := by
  obtain ⟨next, test⟩ := checked regs limit small
  refine ⟨next, ?_⟩
  have step := code.room rv t
  dsimp only at step
  by_cases bad : sequenceCount w m = 0 ∨ matchRoom w m/3 < sequenceCount w m
  · rw [if_pos (test.mpr bad)] at step
    rw [if_pos (by omega)]
    have full := (hit.then_tail image (by decide) step).weaken 1
    rw [show 1+(fuel+9) = fuel+10 by omega] at full
    exact full
  rw [if_neg (fun h => bad (test.mp h))] at step
  have go := hit.then_tail image (by decide) step
  have last := code.empty rv (countRoom rv t)
  rw [next.left] at last
  split at last
  · rw [if_pos (by omega)]
    exact go.then_tail image (by decide) last
  rw [if_neg (by omega)]
  exact go.then_tail image (by decide) last

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
