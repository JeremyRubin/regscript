import CellWriteShadowDirty

/-! Expose byte-level postconditions for the shadow write. The
  source comes from the incoming memory even if a future caller
  supplies a span overlapping the destination. -/
namespace RegScript.RV64.SailProof.CellWrite

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc p n d fuel cell index workspace slot ptr width shadow : Nat}
  {mask machine : Nat}
  {dirty dst src : Nat}

def shadowRAM (m : RAM) (d shadow index p n dirty : Nat) :=
  let a := Link.moveBytes m (payload shadow index) p n
  mark (setLength a shadow index n) d dirty index

theorem shadowRAM.length (small : index < 15) (bound : n ≤ 520)
    (apart : shadow+7830 ≤ d+1874 ∨ d+1876 ≤ shadow) :
    readLE (shadowRAM m d shadow index p n dirty) 2 (shadow + 2 * index) = n := by
  unfold shadowRAM mark setLength
  refine (read_same _ _ (fun k lo hi => store_outside _ _ _ _ _ (by omega))).trans ?_
  exact read_store _ _ _ _ (by omega)

theorem shadowRAM.bytes (small : index < 15) (bound : n ≤ 520)
    (apart : shadow+7830 ≤ d+1874 ∨ d+1876 ≤ shadow) (i : Nat) (inside : i < n) :
    shadowRAM m d shadow index p n dirty (payload shadow index + i) = m (p + i) := by
  unfold shadowRAM mark setLength
  rw [store_outside _ _ _ _ _ (by unfold payload; omega),
    store_outside _ _ _ _ _ (by unfold payload; omega)]
  exact Link.moveBytes.read _ inside

theorem shadowRAM.keep {k : Nat}
    (data : k < payload shadow index ∨ payload shadow index+n ≤ k)
    (slot : k < shadow + 2 * index ∨ shadow + 2 * index+2 ≤ k)
    (flags : k < d+1874 ∨ d+1876 ≤ k) :
    shadowRAM m d shadow index p n dirty k = m k := by
  unfold shadowRAM mark setLength
  rw [store_outside _ _ _ _ _ flags, store_outside _ _ _ _ _ slot]
  exact if_neg (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.CellWrite
