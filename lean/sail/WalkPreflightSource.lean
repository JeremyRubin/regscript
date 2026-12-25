import WalkPreflightData
import WalkPreflightStep

/-! A scan may initialize the reader before it calls walk_step. Keep
  the external inputs independent of every byte in the reader. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v w t : Registers} {pc p start d addr : Nat}
  {m a z : RAM} {wire : List UInt8} {st : State} {s : Cpu}
  {dir : ReleaseControl.Directory} {current : Option Nat} {bytes text : List Nat}
variable {site fuel : Nat} {u r : Registers} {result : Wire.PreflightResult}

def Scratch (v : Registers) (a m : RAM) : Prop :=
  ∀ i, (i < v 2-256 ∨ v 2 ≤ i) → (i < v 12 ∨ v 12+472 ≤ i) → a i = m i

theorem Scratch.after (first : Scratch v a m) (later : ScanChanges v z a) :
    Scratch v z m :=
  fun i sp state => (later i sp (by omega) (by omega)).trans (first i sp state)

theorem Cell.retain {n key value : Nat} (c : Cell domain v m n key value)
    (change : Scratch v a m) : Cell domain v a n key value := by
  have := c.stack
  have := c.state
  exact ⟨c.toRegion, (read_same _ _ fun i lo hi =>
    change i (by omega) (by omega)).trans c.read⟩

theorem Source.retain (src : Source domain v p addr bytes wire m) (change : Scratch v a m) :
    Source domain v p addr bytes wire a := by
  refine ⟨src.wireAt, ?_, src.bound, src.nonnull, ?_, src.rodata, src.room,
    src.stack, src.state, src.apart, src.ordinals, src.ordinal⟩
  · intro i b found
    have limit : i < wire.length := List.getElem?_eq_some_iff.mp found |>.choose
    have := src.wireAt.state
    have := src.wireAt.stack
    exact (read_same _ _ fun j lo hi =>
      change j (by omega) (by omega)).trans (src.byte i b found)
  have := src.rom.stack
  have := src.rodata
  refine ⟨⟨src.rom.mapped, ?_⟩, src.rom.covers, src.rom.stack, src.rom.cursor⟩
  intro i bound
  exact (change _ (by omega) (by omega)).trans (src.rom.bytes i bound)

theorem Contents.retain (data : Contents domain v m d p dir current) (change : Scratch v a m) :
    Contents domain v a d p dir current := by
  refine ⟨data.nonnull, data.pool.retain change, data.count.retain change, data.small,
    fun i h => (data.bank i h).retain change, data.routines, data.returns,
    data.total.retain change, data.limited, fun h => (data.calls h).retain change, ?_⟩
  obtain ⟨table, origin, here, lookup⟩ := data.lookup
  refine ⟨table, origin, here, ?_⟩
  intro id arity found
  obtain ⟨pointer, field, defined⟩ := lookup id arity found
  refine ⟨pointer.retain change, field.retain change, ?_⟩
  intro present
  obtain ⟨offset, entry, location⟩ := defined present
  exact ⟨offset, entry, location.retain change⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
