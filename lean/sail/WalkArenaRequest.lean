import WalkArenaResident
import WalkArenaSize

/-! The allocator call encodes its kind in both the target and
  calling convention. The link for calloc precedes a jump around
  the function epilogue. malloc returns directly to the null test. -/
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

def allocPC (zero : Bool) := if zero then 49157 else 49156
def allocLink (site : Nat) (zero : Bool) := if zero then site+58 else site+164

structure ArenaRequest (w : Registers) (site size : Nat) (zero : Bool) : Prop where
  link : w 1 = address (allocLink site zero)
  args : if zero then w 10 = 1 ∧ w 11 = size else w 10 = size
  positive : 0 < size
  limit : size ≤ 520000

private theorem savedCall (w : Registers) (pc value : Nat) :
    Restores w (put (put w 10 value) 1 (address pc)) := by
  intro k ne quiet
  have free : k ≠ 10 := by simp [volatile] at quiet; omega
  simp only [put, ne, free, ↓reduceIte]

theorem ArenaChoice.request (code : ArenaChoice (loadLinked text 0) site)
    (image : Link.Image text) (zero : Bool)
    (hit : Link.AtPC text domain s fuel (if zero then site+55 else site+161) w m)
    (length : w 11 = size) (positive : 0 < size) (limit : size ≤ 520000) :
    ∃ t, Link.AtPC text domain s (fuel+3) (allocPC zero) t m ∧
      Restores w t ∧ ArenaRequest t site size zero := by
  cases zero with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hit
    have copy : rv.plus (w 11) 0 = size := by
      rw [length]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨_, ?_, savedCall w (site+164) (rv.plus (w 11) 0), rfl, copy, positive, limit⟩
    apply hit.then_tail image (by decide)
    rw [code.fresh, Replay.direct_call code.malloc]
    rfl
  | true =>
    simp only [↓reduceIte] at hit
    refine ⟨_, ?_, savedCall w (site+58) (rv.plus 0 1), rfl, ?_, positive, limit⟩
    · apply hit.then_tail image (by decide)
      rw [code.zero, Replay.direct_call code.calloc]
      rfl
    exact And.intro rfl length

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
