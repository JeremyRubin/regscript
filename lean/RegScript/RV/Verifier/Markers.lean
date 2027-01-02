import RegScript.RVRam
import RegScript.RV.Segment
import RegScript.RV.Verifier.Code

/-! The header has been read. Follow both retired timelock encodings
through the actual jump table and the mask test to the return epilogue. -/
namespace RegScript.RV64.Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def walkStep := 1340

theorem effect_table :
    dataAddress = 0x1bca0 ∧
    readLE (fun i => (rodata[i]?.getD 0).toUInt8) 4 12 = address (walkStep+179) := by
  decide +kernel

private theorem branch (op : Alu) (w : Registers) (k : Nat) :
    runSegment code op (k+4) (walkStep+179) w =
      let t := put w 10 (op.plus 0 83)
      if w 15 = op.plus 0 83 then runSegment code op (k+2) (walkStep+274) t
      else
        let u := put t 10 (op.plus 0 84)
        if w 15 ≠ op.plus 0 84 then runSegment code op k (walkStep+322) u
        else runSegment code op k (walkStep+183) u := rfl

private theorem group (op : Alu) (w : Registers) (k : Nat) :
    runSegment code op (k+4) (walkStep+322) w =
      let diff := op.plus (w 15) (2^64-92)
      let offset := op.mask diff 255
      let t := put (put (put w 10 diff) 11 offset) 10 (op.plus 0 2)
      if op.plus 0 2 < offset then runSegment code op k (walkStep+397) t
      else runSegment code op k (walkStep+326) t := rfl

private theorem mask (op : Alu) (w : Registers) :
    runSegment code op 5 (walkStep+397) w =
      let bitmap := op.plus 65536 (2^64-997)
      let shifted := op.right bitmap (w 13 % 64)
      let bit := op.mask shifted 1
      let t := put (put (put (put w 11 65536) 11 bitmap) 11 shifted) 11 bit
      if bit ≠ 0 then .tail (address (walkStep+170)) t
      else .tail (address (walkStep+402)) t := rfl

/-- The high nibble selects table slot three. From that slot's target
to the epilogue neither retired encoding fetches an operand. The return
register carries SUCCESS even if the leaf has no bytes left. -/
theorem timelock_markers (w : Registers) (header : Nat)
    (marker : header = 0x5a ∨ header = 0x5b)
    (byte : w 15 = header) (low : w 13 = header % 16) :
    ∃ t, runSegment code rv 13 (walkStep+179) w =
      .tail (address (walkStep+170)) t ∧ t 10 = 2 := by
  have other : w 15 ≠ rv.plus 0 83 := by
    rw [byte]; rcases marker with rfl | rfl <;> decide
  have short : w 15 ≠ rv.plus 0 84 := by
    rw [byte]; rcases marker with rfl | rfl <;> decide
  have skip : rv.plus 0 2 < rv.mask (rv.plus (w 15) (2^64-92)) 255 := by
    rw [byte]; rcases marker with rfl | rfl <;> decide
  have bit : rv.mask (rv.right (rv.plus 65536 (2^64-997)) (w 13 % 64)) 1 ≠ 0 := by
    rw [low]; rcases marker with rfl | rfl <;> decide
  rw [branch rv w 9]
  dsimp only
  rw [if_neg other, if_pos short, group rv _ 5]
  dsimp only
  rw [if_pos (show rv.plus 0 2 < rv.mask (rv.plus ((put (put w 10 (rv.plus 0 83)) 10 (rv.plus 0 84)) 15) (2^64-92)) 255
        from skip), mask]
  dsimp only
  split
  · exact ⟨_, rfl, rfl⟩
  · rename_i zero
    exact False.elim (zero bit)

end RegScript.RV64.Verifier
