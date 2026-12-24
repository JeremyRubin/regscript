import WalkArenaCursorCode

/-! Store the ages pointer in the deque, then check the arguments
  and link of the conditional memset against the parsed cursor count. -/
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

theorem CursorCode.point (code : CursorCode (loadLinked text 0) site) (image : Link.Image text)
    (space : ArenaSpace domain v workspace slots width)
    (hit : Link.AtPC text domain s fuel (site+179) w m)
    (args : TableArgs domain v w) (regs : ArenaRegs w workspace count) :
    ∃ t, Link.AtPC text domain s (fuel+3) (if count = 0 then site+186 else site+182) t
        (agesRAM v m workspace) ∧ Restores w t ∧ t 10 = workspace+16 := by
  have := args.stack.room
  have := args.state
  have := space.fits
  have keep : Restores w (put w 10 (workspace+16)) := by
    intro k _ quiet
    have free : k ≠ 10 := by simp [volatile] at quiet; omega
    exact if_neg free
  refine ⟨_, ?_, keep, rfl⟩
  apply hit.then_segment image (by decide)
  rw [code.ages, regs.base, regs.cursors, args.baseAddress,
    show rv.plus workspace 16 = workspace+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 2+9728) 24 = v 2+9752 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store rfl ?_
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem ageValues (op : Alu) (w : Registers) (pc : Nat) :
    let t := put (put (put w 12 (op.left (w 18) 2)) 11 (op.plus 0 0)) 1 (address pc)
    Restores w t ∧ t 1 = address pc ∧ t 10 = w 10 ∧ t 11 = op.plus 0 0 ∧
    t 12 = op.left (w 18) 2 := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro k ne quiet
  have free : k ≠ 11 ∧ k ≠ 12 := by simp [volatile] at quiet; omega
  simp only [put, ne, free, ↓reduceIte]

theorem CursorCode.transfer (code : CursorCode (loadLinked text 0) site) (image : Link.Image text)
    (space : ArenaSpace domain v workspace slots width)
    (hit : Link.AtPC text domain s fuel (site+182) w m)
    (dest : w 10 = workspace+16) (number : w 18 = count) (small : count ≤ 255) :
    ∃ t, Link.AtPC text domain s (fuel+4) 49153 t m ∧ Link.FillCall domain t (site+186) ∧
      Restores w t ∧ t 10 = workspace+16 ∧ t 11 = 0 ∧ t 12 = 4*count := by
  obtain ⟨same, link, ptr, byte, len⟩ := ageValues rv w (site+186)
  have := space.fits
  have := space.headerSize
  have scaled : rv.left (w 18) 2 = 4*count := by
    simp only [number, rv, slli, Nat.shiftLeft_eq]
    omega
  have length := len.trans scaled
  rw [dest] at ptr
  refine ⟨_, ?_, ⟨link, ?_, ?_⟩, same, ptr, byte, length⟩
  · apply hit.then_tail image (by decide)
    rw [code.setup, Replay.direct_call code.call]
  · rw [ptr, length]; omega
  rw [ptr, length]
  exact fun k lo hi => space.mapped k (by omega) (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
