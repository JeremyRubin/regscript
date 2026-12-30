import RegScript.RVRam
import RegScript.RV.Segment
import RegScript.RV.Verifier.Code

/-! The header has been read. Follow both retired timelock encodings
through the actual jump table and the mask test to the return epilogue. -/
namespace RegScript.RV64.Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def walkHeader := 1538

theorem effect_table :
    dataAddress = 0x19a00 ∧
    readLE (fun i => (rodata[i]?.getD 0).toUInt8) 4 12 = address (walkHeader+127) := by
  decide +kernel

private theorem branch (op : Alu) (w : Registers) (k : Nat) :
    runSegment code op (k+2) (walkHeader+127) w =
      let t := put w 10 (op.plus 0 83)
      if w 14 ≠ op.plus 0 83 then runSegment code op k (walkHeader+211) t
      else runSegment code op k (walkHeader+129) t := rfl

private theorem group (op : Alu) (w : Registers) (k : Nat) :
    runSegment code op (k+3) (walkHeader+211) w =
      let offset := op.plus (w 14) (2^64-92)
      let t := put (put w 15 offset) 10 (op.plus 0 2)
      if op.plus 0 2 < offset then runSegment code op k (walkHeader+227) t
      else runSegment code op k (walkHeader+214) t := rfl

private theorem mask (op : Alu) (w : Registers) :
    runSegment code op 5 (walkHeader+227) w =
      let bitmap := op.plus 65536 (2^64-997)
      let shifted := op.right bitmap (w 8 % 64)
      let bit := op.mask shifted 1
      let t := put (put (put (put w 14 65536) 14 bitmap) 14 shifted) 14 bit
      if bit ≠ 0 then .tail (address (walkHeader+391)) t
      else .tail (address (walkHeader+232)) t := rfl

/-- The high nibble selects table slot three. From that slot's target
to the epilogue neither retired encoding fetches an operand. The return
register carries SUCCESS even if the leaf has no bytes left. -/
theorem timelock_markers (w : Registers) (header : Nat)
    (marker : header = 0x5a ∨ header = 0x5b)
    (byte : w 14 = header) (low : w 8 = header % 16) :
    ∃ t, runSegment code rv 10 (walkHeader+127) w =
      .tail (address (walkHeader+391)) t ∧ t 10 = 2 := by
  have other : w 14 ≠ rv.plus 0 83 := by
    rw [byte]; rcases marker with rfl | rfl <;> decide
  have skip : rv.plus 0 2 < rv.plus (w 14) (2^64-92) := by
    rw [byte]; rcases marker with rfl | rfl <;> decide
  have bit : rv.mask (rv.right (rv.plus 65536 (2^64-997)) (w 8 % 64)) 1 ≠ 0 := by
    rw [low]; rcases marker with rfl | rfl <;> decide
  rw [branch rv w 8]
  dsimp only
  rw [if_pos other, group rv _ 5]
  dsimp only
  rw [if_pos (show rv.plus 0 2 < rv.plus ((put w 10 (rv.plus 0 83)) 14) (2^64-92)
        from skip), mask]
  dsimp only
  split
  · exact ⟨_, rfl, rfl⟩
  · rename_i zero
    exact False.elim (zero bit)

end RegScript.RV64.Verifier
