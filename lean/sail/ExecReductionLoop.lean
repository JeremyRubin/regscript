import ExecReductionLoopIterate
import ExecJoinBitsReadLength

/-! The empty maximum takes its own zero-result exit. The nonempty
  cases initialize both cursors and share the same fold invariant. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseReduction

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m : RAM}
  {text : List Nat} {pc start fuel p q acc i : Nat} {mode : Mode}
  {x y flags : UInt8} {xs ys : List UInt8}

private theorem Control.begin (code : Control (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+entry mode) w m) :
    if w 15 = 0 then
      ∃ n, Link.AtPC text domain s n (start+809) (put w 14 0) m
    else
      ∃ n, Link.AtPC text domain s n (start+entry mode+2) (put w (accumulator mode) 0) m := by
  by_cases maximum : mode = .linf
  · subst mode
    have test := code.maximum w
    split
    · rename_i empty
      rw [if_pos empty] at test
      exact ⟨_, (hit.then_tail image (by decide) test).then_tail image (by decide) (code.empty w)⟩
    rename_i live
    rw [if_neg live] at test
    exact ⟨_, (hit.then_tail image (by decide) test).then_tail image (by decide) (code.clear w)⟩
  have test := code.zero mode maximum w
  dsimp only at test
  rw [accumulator, if_neg maximum]
  split
  · rename_i empty
    rw [if_pos empty] at test
    exact ⟨_, hit.then_tail image (by decide) test⟩
  rename_i live
  rw [if_neg live] at test
  exact ⟨_, hit.then_tail image (by decide) test⟩

theorem Code.run (code : Code (loadLinked text 0) start)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+entry mode) w m)
    (active : ByteCaller domain v w pc m) (flag : w 10 = flags.toNat)
    (first : w 13 = p) (second : w 11 = q) (size : w 15 = xs.length)
    (left : SourceOp.Borrow domain m p xs)
    (right : (∃ pivot : UInt8, q = 0 ∧ ys = List.replicate xs.length pivot ∧ w 12 = pivot.toNat) ∨
      (q ≠ 0 ∧ SourceOp.Borrow domain m q ys ∧ ys.length = xs.length))
    (small : xs.length ≤ 520) :
    Done text domain s v pc start m flags ((xs.zip ys).foldl (ReleaseReduction.step mode) 0) := by
  have init := code.control.begin image hit
  by_cases empty : xs = []
  · subst xs
    rw [if_pos (show w 15 = 0 from size)] at init
    obtain ⟨_, done⟩ := init
    exact ⟨_, _, active.temp 14 0 (by decide), flag, rfl, done⟩
  have nz := List.length_pos_iff.mpr empty
  rw [if_neg (by omega)] at init
  obtain ⟨_, next⟩ := init
  let u := put w (accumulator mode) 0
  let r := initial rv u
  have live := next.then_tail image (by decide) (code.control.setup mode rv u)
  have held : ByteCaller domain v r pc m := by
    unfold r initial u
    iterate 2 refine ByteCaller.temp ?_ _ _ (by decide)
    exact active.temp _ _ (by unfold accumulator; split <;> decide)
  have regs : r 10 = w 10 ∧ r 11 = w 11 ∧ r 12 = w 12 ∧ r 13 = w 13 ∧
      r 15 = rv.plus (w 13) (w 15) ∧ r 16 = rv.plus (w 11) 0 ∧ r (accumulator mode) = 0 := by
    unfold r initial u accumulator
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨r10, r11, r12, r13, r15, r16, zero⟩ := regs
  rw [first] at r13
  have stop : r 15 = p+xs.length := by
    rw [r15, first, size]
    exact Nat.mod_eq_of_lt left.room
  have data : Right domain m r ys ∧ ys.length = xs.length := by
    rcases right with ⟨pivot, clear, rfl, rhs⟩ | ⟨nz, borrow, len⟩
    · exact ⟨.inl ⟨pivot, r11.trans (second.trans clear), by rw [List.length_replicate],
        r12.trans rhs⟩, List.length_replicate⟩
    have := borrow.room
    refine ⟨.inr ⟨by rwa [r11, second], ?_⟩, len⟩
    rw [r16, second, show rv.plus q 0 = q from Nat.mod_eq_of_lt (by omega)]
    exact borrow
  exact code.iterate (w := r) image live held (r10.trans flag) (by rw [r13]; exact left)
    data.1 (by rw [r13]; exact stop) empty data.2 zero (i := 0) (Nat.zero_le _) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
