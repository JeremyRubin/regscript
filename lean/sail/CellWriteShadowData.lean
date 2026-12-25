import CellWriteShadowCode

/-! Layout of the 15 shadow registers. Lengths occupy the first
  30 bytes, followed by fifteen independent 520-byte slots. -/
namespace RegScript.RV64.SailProof.CellWrite

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc p n d fuel cell index workspace slot ptr width shadow : Nat}
  {mask machine : Nat}
  {dirty dst src : Nat}

def payload (shadow index : Nat) := shadow+30+520 * index

structure Region (domain : Nat → Prop) (v : Registers) (p n : Nat) : Prop where
  room : p+n ≤ 2^64
  mapped : Mapped domain n p
  outside : p+n ≤ base v ∨ v 2 ≤ p

structure Shadow (domain : Nat → Prop) (v : Registers) (m : RAM)
    (machine d shadow dirty : Nat) : Prop where
  storage : Region domain v shadow 7830
  pointer : Field domain v m 8 (d+1864) shadow
  pool : Field domain v m 8 (machine+352) d
  flags : Field domain v m 2 (d+1874) dirty
  apart : shadow+7830 ≤ machine+352 ∨ machine+360 ≤ shadow
  separate : shadow+7830 ≤ d+1874 ∨ d+1876 ≤ shadow

theorem Field.keep {size addr val : Nat}
    (data : Field domain v m size addr val)
    (same : ∀ k, addr ≤ k → k < addr+size → a k = m k) :
    Field domain v a size addr val :=
  {data with value := (read_same _ _ same).trans data.value}

theorem Shadow.savedFields (data : Shadow domain v m machine d shadow dirty)
    (stack : Stack domain v pc) : Shadow domain v (saved v m) machine d shadow dirty :=
  {data with
    pointer := {data.pointer with value := data.pointer.savedWord stack}
    pool := {data.pool with value := data.pool.savedWord stack}
    flags := {data.flags with value := data.flags.savedWord stack}}

theorem Shadow.slotRegion (data : Shadow domain v m machine d shadow dirty)
    (small : index < 15) (bound : n ≤ 520) : Region domain v (payload shadow index) n := by
  have := data.storage.room
  have := data.storage.outside
  unfold payload
  exact ⟨by omega, fun k lo hi => data.storage.mapped k (by omega) (by omega), by omega⟩

theorem Region.keepMove (data : Region domain v dst n)
    (k : Nat) (lo : base v+8 ≤ k) (hi : k < v 2) :
    Link.moveBytes m dst src n k = m k := by
  have := data.outside
  unfold base at *
  exact if_neg (by omega)

theorem Shadow.moved (data : Shadow domain v m machine d shadow dirty)
    (small : index < 15) (bound : n ≤ 520) :
    let a := Link.moveBytes m (payload shadow index) p n
    Field domain v a 8 (machine+352) d ∧ Field domain v a 2 (d+1874) dirty := by
  have := data.apart
  have := data.separate
  dsimp only
  refine ⟨data.pool.keep ?_, data.flags.keep ?_⟩
  all_goals exact fun k lo hi => if_neg (by unfold payload; omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.CellWrite
