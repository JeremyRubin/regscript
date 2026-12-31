import ZstdPC
import Zstd.Sequence.AdvanceCode
import Zstd.Sequence.StatesBits
import Link.Effects

/-! The position write must leave the saved bit count intact. The
    caller reloads that count after returning from advance. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM}
  {fuel pos count remaining room length left : Nat}

private theorem AdvanceCode.invoke (code : AdvanceCode (loadLinked text 0) ZstdPC.block ZstdPC.advance)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel ZstdPC.advance w m)
    (link : w 1 = address (ZstdPC.block+954)) (out : w 10 = w 8) (size : w 11 = count)
    (fits : w 8+160 < 2^64) (posMap : Mapped domain 4 (w 8+8))
    (posRead : readLE m 4 (w 8+8) = pos) (callbackMap : Mapped domain 8 (w 8+160))
    (callback : readLE m 8 (w 8+160) = 0) (small : pos+count < 2^31) :
    Link.AtPC text domain s (fuel+6) (ZstdPC.block+954) (advanceRegs rv w pos 0)
      (storeLE m 4 (w 8+8) (pos+count)) := by
  have value : rv.low (advanceRegs rv w pos 0 11) = pos+count := by
    change addw (sx 32 pos) (w 11) % 2^32 = _
    rw [size,sx,if_pos (by omega),addw,Nat.mod_eq_of_lt (by omega : pos+count < 2^32),
      sx,if_pos small,Nat.mod_eq_of_lt (by omega)]
  have saved : Link.AtPC text domain s (fuel+5) (ZstdPC.advance+18) (advanceRegs rv w pos 0)
      (storeLE m 4 (w 8+8) (pos+count)) := by
    apply hit.then_segment image (by decide)
    rw [code.update,out,show rv.plus (w 8) 8 = w 8+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (w 8) 160 = w 8+160 from Nat.mod_eq_of_lt fits]
    exact Link.Reaches.load posMap posRead (Link.Reaches.load callbackMap callback
      (Link.Reaches.store value (Link.Reaches.tail _ _ _ _)))
  have ret := code.ret rv (advanceRegs rv w pos 0)
  rw [show advanceRegs rv w pos 0 1 = address (ZstdPC.block+954) from link,
    show jalrTarget (address (ZstdPC.block+954)) 0 = address (ZstdPC.block+954) by decide,
    dispatch_zero] at ret
  exact saved.then_tail image (by decide) ret

private theorem advanceNext.values (op : Alu) (w : Registers) (left : Nat) :
    let r := advanceNext op w left
    r 31 = left ∧ r 27 = op.subWord (w 27) (w 21) ∧ r 15 = op.plus 0 63 ∧
      ∀ i, i ∉ [15,27,31] → r i = w i := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro i free
  simp at free
  simp only [advanceNext,put,free,↓reduceIte]

/-- A page callback may return directly to this instruction without
    an intervening linked step, so expose the countdown segment. -/
theorem AdvanceCode.resume (code : AdvanceCode (loadLinked text 0) ZstdPC.block ZstdPC.advance)
    (more : w 26 = remaining) (space : w 27 = room) (len : w 21 = length)
    (stack : w 2+40 < 2^64) (slot : Mapped domain 8 (w 2+40))
    (spill : readLE m 8 (w 2+40) = left) (enough : length ≤ room) (low : room < 2^31) :
    ∃ r, r 31 = left ∧ r 27 = room-length ∧ r 15 = 63 ∧
      (∀ i, i ∉ [15,27,31] → r i = w i) ∧
      Link.Reaches domain (runSegment (loadLinked text 0) rv 4 (ZstdPC.block+954) w) m
        ⟨address (if remaining = 0 then ZstdPC.block+1480 else ZstdPC.block+958),r,m⟩ := by
  obtain ⟨cursor,budget,limit,keep⟩ := advanceNext.values rv w left
  rw [space,len,wordDifference enough low] at budget
  refine ⟨_,cursor,budget,limit,keep,?_⟩
  rw [code.next,show rv.plus (w 2) 40 = w 2+40 from Nat.mod_eq_of_lt stack]
  refine Link.Reaches.load slot spill ?_
  dsimp only
  rw [more]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem AdvanceCode.run (code : AdvanceCode (loadLinked text 0) ZstdPC.block ZstdPC.advance)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (ZstdPC.block+952) w m)
    (out : w 10 = w 8) (size : w 11 = count) (more : w 26 = remaining)
    (space : w 27 = room) (len : w 21 = length) (fits : w 8+160 < 2^64)
    (posMap : Mapped domain 4 (w 8+8)) (posRead : readLE m 4 (w 8+8) = pos)
    (callbackMap : Mapped domain 8 (w 8+160)) (callback : readLE m 8 (w 8+160) = 0)
    (small : pos+count < 2^31) (stack : w 2+40 < 2^64) (slot : Mapped domain 8 (w 2+40))
    (spill : readLE m 8 (w 2+40) = left) (apart : w 2+48 ≤ w 8+8 ∨ w 8+12 ≤ w 2+40)
    (enough : length ≤ room) (low : room < 2^31) :
    ∃ r, r 31 = left ∧ r 27 = room-length ∧ r 15 = 63 ∧
      (∀ i, i ∉ [1,6,11,12,15,27,31] → r i = w i) ∧
      Link.AtPC text domain s (fuel+12) (if remaining = 0 then ZstdPC.block+1480 else ZstdPC.block+958)
        r (storeLE m 4 (w 8+8) (pos+count)) := by
  have entered := hit.then_tail image (by decide) (Replay.direct_call code.call w)
  have back := code.invoke image entered rfl out size fits posMap posRead callbackMap callback small
  have read : readLE (storeLE m 4 (w 8+8) (pos+count)) 8 (w 2+40) = left :=
    (read_same _ _ (fun i lo hi => store_outside _ _ _ _ _ (by omega))).trans spill
  obtain ⟨r,cursor,budget,limit,same,done⟩ :=
    code.resume (w := advanceRegs rv (put w 1 (address (ZstdPC.block+954))) pos 0)
      more space len stack slot read enough low
  refine ⟨r,cursor,budget,limit,?_,back.then_segment image (k := 4) (by decide) done⟩
  intro i free
  simp at free
  rw [same i (by simp; omega)]
  simp only [advanceRegs,put,free,↓reduceIte]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
