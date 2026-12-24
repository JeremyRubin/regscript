import WalkExplicitTape

/-! After the count store the committed vector consists of the old
  IDs followed by one copy of this bank number per new cursor. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel pc addr workspace n i j used left : Nat}
  {hdr : Compute.Header} {xs ys tail : ReleaseDirectory.Wire} {program : List UInt8}
  {ids : List UInt8} {banks : List ReleaseDirectory.Bank} {bank : ReleaseDirectory.Bank}
  {base layout raw cap cursors count : Nat}

def boundRAM (v : Registers) (m : RAM) (i count raw : Nat) :=
  cursorRAM v (filledRAM v m i count raw) (count+raw/4096)

theorem boundRAM.writes (fits : count+raw/4096 ≤ 255) :
    BankWrites v (boundRAM v m i count raw) m := by
  apply (filledRAM.writes (m := m) (v := v) (i := i) fits).trans
  intro k _ d _ _ _
  exact store_outside _ _ _ _ _ (by omega)

theorem boundRAM.keep (fits : count+raw/4096 ≤ 255) (k : Nat)
    (usedCount : k < v 2+9736 ∨ v 2+9740 ≤ k)
    (vector : k < v 2+9776+count ∨ v 2+10031 ≤ k)
    (code : k < v 2+10560 ∨ v 2+10564 ≤ k) : boundRAM v m i count raw k = m k :=
  (store_outside _ _ _ _ _ usedCount).trans (filledRAM.keep fits k vector code)

private theorem filledID (j : Nat) (lo : count ≤ j) (hi : j < count+raw/4096) :
    readLE (filledRAM v m i count raw) 1 (v 2+9776+j) = i.toUInt8.toNat := by
  have inside : v 2+9776+count ≤ v 2+9776+j ∧ v 2+9776+j < v 2+9776+count+raw/4096 := by omega
  simp [readLE, filledRAM, cursorFill, Link.fillBytes, inside]

theorem BankTape.bindIDs (tape : BankTape domain v m program origin addr bytes n ids used xs)
    (bounds : FieldBounds domain v origin program.length)
    (fits : ids.length+raw/4096 ≤ 255) (i : Nat) :
    BankTape domain v (boundRAM v m i ids.length raw) program origin addr bytes n
      (ids ++ List.replicate (raw/4096) i.toUInt8) used xs := by
  have size : (ids ++ List.replicate (raw/4096) i.toUInt8).length = ids.length+raw/4096 := by simp
  refine ⟨⟨tape.data.toBankState.keep (boundRAM.writes fits) bounds, ?_, ?_⟩,
    by omega, (read_same _ _ ?_).trans tape.offset, tape.room, ?_⟩
  · rw [size]
    exact read_store _ _ _ _ (by change ids.length+raw/4096 < 2^32; omega)
  · intro j inside
    have hi := inside
    rw [size] at hi
    by_cases old : j < ids.length
    · rw [List.getElem_append_left old]
      exact (read_same _ _ (fun k lo hi => boundRAM.keep fits k (by omega) (by omega)
        (by omega))).trans (tape.data.bank j old)
    rw [List.getElem_append_right (by omega), List.getElem_replicate]
    unfold boundRAM cursorRAM
    rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact filledID j (by omega) hi
  · intro k lo hi; apply boundRAM.keep fits <;> omega
  have := bounds.apart
  apply tape.input.keep
  intro k inside
  unfold programReader at inside
  apply boundRAM.keep fits <;> omega

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
