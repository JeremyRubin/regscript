import BatchPaymentWrite
import Link.Tail

/-! Arguments always use register slots 0 through 14. Verify the
  three rs_write_value guards and the tail jump into write_cell
  without assuming anything about pushes to slot 15. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open CSource.Charge

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {l : Site} {pc p n d ptr fuel writePC index : Nat}
  {work : Work} {calls : UInt32}
variable {cell : Nat}

structure RegisterPath (code : List Insn) (writePC cell : Nat) : Prop where
  push : ∀ op w, runSegment code op 2 writePC w =
    let t := put w 14 (op.plus 0 15)
    if w 11 ≠ t 14 then .tail (address (writePC+9)) t else .tail (address (writePC+2)) t
  indexTest : ∀ op w, runSegment code op 2 (writePC+9) w =
    let t := put w 14 (op.plus 0 14)
    if t 14 < w 11 then .tail (address (writePC+22)) t else .tail (address (writePC+11)) t
  sizeTest : ∀ op w, runSegment code op 2 (writePC+11) w =
    let t := put w 14 (op.plus 0 520)
    if t 14 < w 13 then .tail (address (writePC+22)) t else .tail (address (writePC+13)) t
  jump : Link.tailTarget code (writePC+13) = some (address cell)

private theorem AtWrite.step {next i x : Nat}
    (arg : AtWrite text domain s l writePC v pc d index ptr p n m w)
    (hit : Link.AtPC text domain s fuel next (put w i x) m)
    (scratch : i = 6 ∨ i = 14) :
    AtWrite text domain s l next v pc d index ptr p n m (put w i x) := by
  rcases scratch with rfl|rfl <;>
    exact ⟨⟨_, hit⟩, arg.active.move ((Fixed.refl _).put _ _ (by decide)), arg.link,
      arg.machine, arg.register, arg.pointer, arg.length, arg.next, arg.descriptor⟩

theorem AtWrite.cellEntry
    (arg : AtWrite text domain s l writePC v pc d index ptr p n m w)
    (code : RegisterPath (loadLinked text 0) writePC cell) (image : Link.Image text)
    (reg : index < 15) (small : n ≤ 520) :
    ∃ t, AtWrite text domain s l cell v pc d index ptr p n m t := by
  obtain ⟨_, hit⟩ := arg.hit
  have first := code.push rv w
  dsimp only at first
  rw [if_pos (show w 11 ≠ put w 14 (rv.plus 0 15) 14 by
    rw [arg.register]; change index ≠ 15; omega)] at first
  have a := arg.step (hit.then_tail image (by decide) first) (.inr rfl)
  obtain ⟨_, hit⟩ := a.hit
  have second := code.indexTest rv (put w 14 (rv.plus 0 15))
  dsimp only at second
  rw [a.register, show ∀ r, put r 14 (rv.plus 0 14) 14 = 14 from fun _ => rfl,
    if_neg (show ¬ 14 < index by omega)] at second
  have b := a.step (hit.then_tail image (by decide) second) (.inr rfl)
  obtain ⟨_, hit⟩ := b.hit
  have third := code.sizeTest rv (put (put w 14 (rv.plus 0 15)) 14 (rv.plus 0 14))
  dsimp only at third
  rw [b.length, show ∀ r, put r 14 (rv.plus 0 520) 14 = 520 from fun _ => rfl,
    if_neg (show ¬ 520 < n by omega)] at third
  have c := b.step (hit.then_tail image (by decide) third) (.inr rfl)
  obtain ⟨_, hit⟩ := c.hit
  obtain ⟨_, tail⟩ := Link.tailJump code.jump
  exact ⟨_, c.step (hit.then_tail image (by decide) (tail _)) (.inl rfl)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
