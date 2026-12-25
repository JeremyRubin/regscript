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

/-- All callers share the three guards and the tail jump. Only
    the comparison scratch and the jump register are clobbered. -/
theorem RegisterPath.enter
    (path : RegisterPath (loadLinked text 0) writePC cell) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel writePC w m) (reg : w 11 < 15) (small : w 13 ≤ 520) :
    ∃ t, Preserved w t ∧ (∀ i, i ≠ 6 → i ≠ 14 → t i = w i) ∧
      Link.AtPC text domain s (fuel+2+2+2+2) cell t m := by
  have first := path.push rv w
  dsimp only at first
  rw [if_pos (show w 11 ≠ put w 14 (rv.plus 0 15) 14 from Nat.ne_of_lt reg)] at first
  let a := put w 14 (rv.plus 0 15)
  have step := hit.then_tail image (by decide) first
  have second := path.indexTest rv a
  dsimp only at second
  rw [show a 11 = w 11 from rfl, show put a 14 (rv.plus 0 14) 14 = 14 from rfl,
    if_neg (show ¬ 14 < w 11 by omega)] at second
  let b := put a 14 (rv.plus 0 14)
  have test := step.then_tail image (by decide) second
  have third := path.sizeTest rv b
  dsimp only at third
  rw [show b 13 = w 13 from rfl, show put b 14 (rv.plus 0 520) 14 = 520 from rfl,
    if_neg (Nat.not_lt_of_ge small)] at third
  have jump := test.then_tail image (by decide) third
  obtain ⟨_, tail⟩ := Link.tailJump path.jump
  refine ⟨_, ?_, ?_, jump.then_tail image (by decide) (tail _)⟩
  · intro i quiet
    have ne : i ≠ 6 ∧ i ≠ 14 := by simp [volatile] at quiet; omega
    simp only [b, a, put, ne, ↓reduceIte]
  intro i temp scratch
  simp only [b, a, put, temp, scratch, ↓reduceIte]

theorem AtWrite.cellEntry
    (arg : AtWrite text domain s l writePC v pc d index ptr p n m w)
    (code : RegisterPath (loadLinked text 0) writePC cell) (image : Link.Image text)
    (reg : index < 15) (small : n ≤ 520) :
    ∃ t, AtWrite text domain s l cell v pc d index ptr p n m t := by
  obtain ⟨_, hit⟩ := arg.hit
  obtain ⟨t, kept, same, done⟩ := code.enter image hit (arg.register ▸ reg) (arg.length ▸ small)
  refine ⟨t, ⟨_, done⟩, arg.active.move (fun i h _ => kept i h), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [same _ (by decide) (by decide)]
  exact arg.link
  exact arg.machine
  exact arg.register
  exact arg.pointer
  exact arg.length
  exact arg.next
  exact arg.descriptor

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
