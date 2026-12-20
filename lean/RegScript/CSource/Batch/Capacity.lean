import RegScript.CSource.Batch.Limit
import RegScript.CSource.Batch.Destination
import RegScript.CSource.Batch.Execution

namespace RegScript.CSource.BatchScratch
open ReleaseControl

/-- A batch read under the restricted cursor budget is the same
read with the ordinary budget. Its second pass sees exactly the
same id table and payload boundary. -/
private theorem batch_read {d : Directory} {k : Nat} {wire rest : Bytes} {b : ReleaseBatch.Batch}
    (ok : ReleaseBatch.read d.routines.length d.banks.length
      (520000 - (restricted d k).bankBytes) wire = some (b,rest)) :
    ReleaseBatch.read d.routines.length d.banks.length (520000 - d.bankBytes) wire = some (b,rest) ∧
    ∃ raw, ReleaseBatch.nativeRaw d.routines.length wire = some (raw,rest) ∧
      raw.banks = b.banks ∧ raw.banks.length ≤ k ∧ BatchCursor.Named raw.arities := by
  simp only [ReleaseBatch.read,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨raw,rem⟩,found,b',decoded,eq⟩ := ok
  cases eq
  simp only [ReleaseBatch.Raw.decode,bind,Option.bind_eq_some_iff] at decoded
  obtain ⟨_,room,_,ar,_,ids,items,recs,eq⟩ := decoded
  cases eq
  have space : 4 * raw.banks.length ≤ 520000 - (restricted d k).bankBytes := by
    apply Classical.byContradiction
    intro h
    simp [guard,h,failure] at room
  unfold restricted at space
  dsimp only at space
  have enough : 4 * raw.banks.length ≤ 520000 - d.bankBytes := by omega
  have named : BatchCursor.Named raw.arities := by
    by_cases h : raw.arities.all (fun b => b.toNat ≤ 15) = true
    · simpa [BatchCursor.Named,List.all_eq_true] using h
    · simp [guard,h,failure] at ar
  refine ⟨?_,raw,by rw [ReleaseBatch.nativeRaw_eq,found],rfl,by omega,named⟩
  simp only [ReleaseBatch.read,found,ReleaseBatch.Raw.decode,bind,Option.bind_some,
    enough,ar,ids,recs]
  rfl

theorem frame_read {d : Directory} {k loops : Nat} {h : UInt8} {tail : Bytes} {f : Frame}
    (ok : frame (restricted d k) false loops h tail = some f) :
    frame d false loops h tail = some f := by
  unfold frame at ok ⊢
  split at ok <;> rename_i base
  · rw [if_pos base]; exact ok
  rw [if_neg base]
  cases tail with
  | nil => cases ok
  | cons kind args =>
    dsimp only at ok ⊢
    split at ok <;> rename_i marker
    · rw [if_pos marker]; exact ok
    rw [if_neg marker]
    split at ok <;> rename_i batch
    · rw [if_pos batch]
      simp only [bind,Option.bind_eq_some_iff] at ok ⊢
      obtain ⟨u,test,⟨b,rest⟩,read,eq⟩ := ok
      exact ⟨u,test,(b,rest),(batch_read (d := d) (k := k) read).1,eq⟩
    rw [if_neg batch]
    exact ok

theorem replay_fits {d : Directory} {k loops : Nat} {h : UInt8} {tail rest : Bytes}
    {b : ReleaseBatch.Batch}
    (ok : frame (restricted d k) false loops h tail = some (.special (.batch b) rest)) :
    ∃ raw, ReleaseBatch.nativeRaw d.routines.length (tail.drop 1) = some (raw,rest) ∧
      raw.banks = b.banks ∧ raw.banks.length ≤ k ∧ BatchCursor.Named raw.arities :=
  (batch_read (d := d) (k := k) (ReleaseExecHeader.batch_wire _ _ _ _ _ _ _ ok)).2

theorem scanned {d : Directory} {code : List Instr} {slots : Nat}
    (parsed : scan d false d.main = .code code) (fits : peak code ≤ slots) :
    scanBytes (restricted d slots) false d.main.length ⟨0,0⟩ d.main = .complete :=
  ((rangeBound d slots d.main.length 0 ⟨0,0⟩ d.main [] code parsed).mpr fits).2

end RegScript.CSource.BatchScratch
