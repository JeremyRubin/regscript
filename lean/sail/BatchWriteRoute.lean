import Link.Tail

/-! Arguments always use register slots 0 through 14. Verify the
  three rs_write_value guards up to the inlined write_cell body
  without assuming anything about pushes to slot 15. -/
namespace RegScript.RV64.SailProof.Batch

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {fuel writePC cell : Nat}

structure RegisterPath (code : List Insn) (writePC cell : Nat) : Prop where
  push : ∀ op w, runSegment code op 2 writePC w =
    let t := put w 14 (op.plus 0 15)
    if w 11 ≠ t 14 then .tail (address (writePC+7)) t else .tail (address (writePC+2)) t
  indexTest : ∀ op w, runSegment code op 3 (writePC+7) w =
    let t := put (put w 15 (op.plus 0 14)) 14 (op.plus 0 0)
    if t 15 < w 11 then .tail (address (writePC+92)) t else .tail (address (writePC+10)) t
  sizeTest : ∀ op w, runSegment code op 2 (writePC+10) w =
    let t := put w 15 (op.plus 0 520)
    if t 15 < w 13 then .tail (address (writePC+92)) t else .tail (address (writePC+12)) t
  entry : writePC+12 = cell

/-- All register destinations share the guards and reach the common
    writer with only the two comparison temporaries changed. -/
theorem RegisterPath.enter
    (path : RegisterPath (loadLinked text 0) writePC cell) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel writePC w m) (reg : w 11 < 15) (small : w 13 ≤ 520) :
    ∃ t, Preserved w t ∧ (∀ i, i ≠ 15 → i ≠ 14 → t i = w i) ∧
      Link.AtPC text domain s (fuel+2+3+2) cell t m := by
  have first := path.push rv w
  dsimp only at first
  rw [if_pos (show w 11 ≠ put w 14 (rv.plus 0 15) 14 from Nat.ne_of_lt reg)] at first
  let a := put w 14 (rv.plus 0 15)
  have step := hit.then_tail image (by decide) first
  have second := path.indexTest rv a
  dsimp only at second
  rw [show a 11 = w 11 from rfl, show put (put a 15 (rv.plus 0 14)) 14 (rv.plus 0 0) 15 = 14 from rfl,
    if_neg (show ¬ 14 < w 11 by omega)] at second
  let b := put (put a 15 (rv.plus 0 14)) 14 (rv.plus 0 0)
  have test := step.then_tail image (by decide) second
  have third := path.sizeTest rv b
  dsimp only at third
  rw [show b 13 = w 13 from rfl, show put b 15 (rv.plus 0 520) 15 = 520 from rfl,
    if_neg (Nat.not_lt_of_ge small)] at third
  have done := test.then_tail image (by decide) third
  rw [path.entry] at done
  refine ⟨_, ?_, ?_, done⟩
  · intro i quiet
    have ne : i ≠ 15 ∧ i ≠ 14 := by simp [volatile] at quiet; omega
    simp only [b, a, put, ne, ↓reduceIte]
  intro i temp scratch
  simp only [b, a, put, temp, scratch, ↓reduceIte]


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
