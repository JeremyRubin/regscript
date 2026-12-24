import WalkRoutineCode

/-! A successful comparison takes the branch over the store. On the
  other path the low 32 bits contain the exact new maximum. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.DepthWalk

variable {domain : Nat → Prop} {v w t : Registers} {pc p start d addr : Nat}
  {m a z : RAM} {wire : List UInt8} {st : State} {s : Cpu}
  {dir : ReleaseControl.Directory} {current : Option Nat} {bytes text : List Nat}
variable {site fuel : Nat} {u r : Registers} {result : Wire.PreflightResult}
variable {slot offset here value previous : Nat} {peak : RoutineDepth.Frames}
  {position : Nat}

theorem comparePeak.reaches (w : Registers) (previous here : Nat) (m : RAM) :
    Link.Reaches domain (comparePeak here previous w) m
      ⟨address (if previous ≥ w 10 then here+1 else here), w, m⟩ := by
  unfold comparePeak
  split <;> exact Link.Reaches.tail _ _ _ _

theorem StorePeak.update (code : StorePeak (loadLinked text 0) here offset)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel
      (if previous ≥ value then here+1 else here) w m)
    (dest : w 22 = slot) (newValue : w 10 = value) (small : value ≤ 32)
    (fits : slot+offset < 2^64) (oldValue : readLE m 4 (slot+offset) = previous) :
    ∃ cost a, Link.AtPC text domain s cost (here+1) w a ∧
      readLE a 4 (slot+offset) = max previous value ∧
      ∀ i, i < slot+offset ∨ slot+offset+4 ≤ i → a i = m i := by
  by_cases skip : previous ≥ value
  · rw [if_pos skip] at hit
    exact ⟨_, _, hit, oldValue.trans (Nat.max_eq_left skip).symm, fun _ _ => rfl⟩
  rw [if_neg skip] at hit
  let z := storeLE m 4 (slot+offset) value
  have done : Link.AtPC text domain s (fuel+1) (here+1) w z := by
    apply hit.then_segment image (by decide)
    rw [code.store, dest, newValue,
      show rv.plus slot offset = slot+offset from Nat.mod_eq_of_lt fits]
    exact Link.Reaches.store (show rv.low value = value from Nat.mod_eq_of_lt (by omega))
      (Link.Reaches.tail _ _ _ _)
  rw [Nat.max_eq_right (show previous ≤ value by omega)]
  exact ⟨_, _, done, read_store _ _ _ _ (show value < 2^32 by omega),
    fun i outside => store_outside _ _ _ _ _ outside⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
