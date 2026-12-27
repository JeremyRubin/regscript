import WalkArenaChoiceCode

/-! The load sign extends resident_slots, the shifts truncate the
  difference to an unsigned word, and the multiply uses all 64 bits.
  Neither width conversion loses information in a valid workspace. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}

private theorem reserveValue (small : slots ≤ 1000) (widthBound : width ≤ 520) :
    rv.mul (rv.right (rv.left (rv.plus (rv.signed 32 (15+slots)) (2^64-15)) 32) 32) width =
      slots*width := by
  have cells :
      rv.right (rv.left (rv.plus (rv.signed 32 (15+slots)) (2^64-15)) 32) 32 = slots := by
    simp only [rv, sx, add, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    split <;> omega
  rw [cells]
  have bound := Nat.mul_le_mul small widthBound
  exact Nat.mod_eq_of_lt (by omega)

private theorem reserveValues (op : Alu) (w : Registers) (slots width : Nat) :
    let t := reserveRegs op w (15+slots) width
    Restores w t ∧ t 10 = width ∧
      t 12 = op.mul (op.right (op.left (op.plus (op.signed 32 (15+slots)) (2^64-15)) 32) 32) width := by
  refine ⟨?_, rfl, rfl⟩
  intro k _ quiet
  have free : k ≠ 10 ∧ k ≠ 12 := by simp [volatile] at quiet; omega
  simp only [reserveRegs, put, free, ↓reduceIte]

theorem ArenaChoice.compare (code : ArenaChoice (loadLinked text 0) site) (image : Link.Image text)
    (space : ArenaSpace domain v workspace slots width) (data : ArenaHeader m workspace slots width)
    (hit : Link.AtPC text domain s fuel (site+154) w m)
    (regs : ArenaRegs w workspace count) (bytes : w 11 = size) :
    ∃ t, Link.AtPC text domain s (fuel+7)
        (if size ≤ slots*width then site+171 else site+161) t m ∧
      Restores w t ∧ t 10 = width ∧ t 11 = size := by
  obtain ⟨same, cell, available⟩ := reserveValues rv w slots width
  rw [reserveValue space.small space.widthBound.2] at available
  have := space.fits
  have := space.headerSize
  refine ⟨_, ?_, same, cell, bytes⟩
  apply hit.then_segment image (by decide)
  rw [code.capacity, regs.offset,
    show rv.plus (workspace+2047) 1025 = workspace+3072 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (workspace+2047) 1029 = workspace+3076 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => space.mapped k (by omega) (by omega)) data.resident ?_
  refine Link.Reaches.load (fun k lo hi => space.mapped k (by omega) (by omega)) data.cell ?_
  simp only [available, bytes, ge_iff_le]
  split <;> exact Link.Reaches.tail _ _ _ _

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
