import BatchInvokeRun

/-! Project the return row and callee reader out of the successful
  call's byte stores. The row writes exactly 14 of its 16 bytes. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {l : Site} {pc p n d ptr fuel origin table : Nat}
  {count : Nat} {live peak : RoutineDepth.Frames}
variable {first len pos depth size k : Nat} {batch : Bool}

theorem saveReader.fields (offset : first < 2^32) (length : len < 2^32)
    (cursor : pos < 2^32) (small : depth < 256) :
    let a := saveReader m p first len pos depth batch
    readLE a 4 p = first ∧ readLE a 4 (p+4) = len ∧ readLE a 4 (p+8) = pos ∧
      readLE a 1 (p+12) = depth ∧ readLE a 1 (p+13) = batch.toNat := by
  dsimp only [saveReader]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · iterate 4 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ offset
  · iterate 3 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ length
  · iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ cursor
  · rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ small
  exact read_store _ _ _ _ (by cases batch <;> decide)

theorem enterReader.fields {rd : Nat} (fits : p < 2^64) (short : len < 2^64) :
    let a := enterReader m rd p len
    readLE a 8 rd = p ∧ readLE a 8 (rd+8) = len ∧ readLE a 8 (rd+16) = 0 := by
  dsimp only [enterReader]
  refine ⟨?_, ?_, read_store _ _ _ _ (by decide)⟩
  · iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ fits
  rw [read_disjoint _ _ _ _ _ _ (by omega)]
  exact read_store _ _ _ _ short

theorem pushedReader.keep (count : k < d+1848 ∨ d+1852 ≤ k)
    (row : k < table+16*n ∨ table+16*n+14 ≤ k)
    (rd : k < v 11 ∨ v 11+24 ≤ k) :
    pushedReader v m d table n first len pos depth p size k = m k := by
  rw [pushedReader, enterReader.keep rd, saveReader.keep row, store_outside _ _ _ _ _ count]

theorem pushedReader.incremented (small : n < 255) (s : d+1852 ≤ v 11) (high : v 11+24 ≤ table) :
    readLE (pushedReader v m d table n first len pos depth p size) 4 (d+1848) = n+1 := by
  refine (read_same _ _ ?_).trans (read_store m 4 (d+1848) (n+1) (by omega))
  intro k lo hi
  rw [pushedReader, enterReader.keep (by omega), saveReader.keep (by omega)]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
