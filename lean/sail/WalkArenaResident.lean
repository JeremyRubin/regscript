import WalkArenaCapacity

/-! On the resident branch storage begins immediately after the
  fifteen register payloads. s1 stays null for the eventual free. -/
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

def residentBase (workspace width : Nat) := workspace+3080+15*width

theorem ArenaSpace.payload (space : ArenaSpace domain v workspace slots width) :
    residentBase workspace width + slots*width ≤ 2^64 := by
  have room := space.room
  unfold residentBase
  unfold workspaceSize at room
  omega

theorem ArenaSpace.resident (space : ArenaSpace domain v workspace slots width)
    (enough : size ≤ slots*width) :
    Mapped domain size (residentBase workspace width) := by
  intro k lo hi
  unfold residentBase at lo hi
  exact space.mapped k (by omega) (by unfold workspaceSize; omega)

private def skipRegisters (op : Alu) (width : Nat) :=
  op.right (op.left (op.subWord (op.left width 4) width) 32) 32

private theorem skipValue (bound : width ≤ 520) :
    skipRegisters rv width = 15*width := by
  have left : rv.left width 4 = width*16 := by
    simp only [rv, slli, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have word : rv.subWord (width*16) width = 15*width := by
    simp only [rv, subw, sx]
    rw [show (width*16 + 2^64 - width) % 2^32 = 15*width by omega, if_pos (by omega)]
  rw [skipRegisters, left, word]
  simp only [rv, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]

private theorem residentValues (op : Alu) (w : Registers) (regs : ArenaRegs w workspace count) :
    let t := residentRegs op w
    Steady w t ∧ ArenaRegs t workspace count ∧ t 9 = op.plus 0 0 ∧
      t 22 = op.plus (op.plus (op.plus (w 19) (skipRegisters op (w 10))) 2047) 1033 := by
  refine ⟨?_, ⟨regs.base, regs.offset, regs.cursors⟩, rfl, rfl⟩
  intro k _ quiet a _ _ _ b
  have free : k ≠ 10 ∧ k ≠ 11 := by simp [volatile] at quiet; omega
  simp only [residentRegs, put, free, a, b, ↓reduceIte]

theorem ArenaChoice.reuse (code : ArenaChoice (loadLinked text 0) site) (image : Link.Image text)
    (space : ArenaSpace domain v workspace slots width)
    (hit : Link.AtPC text domain s fuel (site+171) w m)
    (regs : ArenaRegs w workspace count) (cell : w 10 = width) (enough : size ≤ slots*width)
    (positive : 0 < size) :
    ∃ t, Link.AtPC text domain s (fuel+8) (site+179) t m ∧
      Steady w t ∧ ArenaRegs t workspace count ∧ t 9 = 0 ∧ t 22 = residentBase workspace width := by
  obtain ⟨same, kept, null, pointer⟩ := residentValues rv w regs
  rw [regs.base, cell, skipValue space.widthBound.2] at pointer
  have room := space.payload
  refine ⟨_, ?_, same, kept, null, pointer.trans ?_⟩
  · apply hit.then_tail image (by decide)
    rw [code.resident]
  unfold residentBase at room ⊢
  rw [show rv.plus workspace (15*width) = workspace+15*width from Nat.mod_eq_of_lt (by omega),
    show rv.plus (workspace+15*width) 2047 = workspace+15*width+2047 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (workspace+15*width+2047) 1033 = workspace+15*width+2047+1033 from
      Nat.mod_eq_of_lt (by omega)]
  omega

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
