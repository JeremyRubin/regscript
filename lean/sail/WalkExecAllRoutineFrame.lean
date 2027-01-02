import WalkExecAllDecode

/-! A successful routine scan has ruled out aliases, later calls and nested RESTORE. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

variable {dir : ReleaseControl.Directory} {definition : Option Nat}
  {fuel loops : Nat} {b : UInt8} {tail rest : Bytes} {calls : List Call}
  {f : ReleaseControl.Frame}

/-- Marker checks may be omitted only after the full list of records,
    including the terminating byte, was parsed successfully. -/
private theorem records_clear
    (read : records (arities dir) dir.cursorBanks.length (callMarker dir definition)
      fuel tail = some (.parsed calls rest)) :
    records (arities dir) dir.cursorBanks.length (callMarker dir none)
      fuel tail = some (.parsed calls rest) := by
  induction fuel generalizing tail calls with
  | zero => cases tail <;> contradiction
  | succ fuel ih =>
    cases tail with
    | nil => contradiction
    | cons id bs =>
      rw [records] at read ⊢
      by_cases endList : id = 255
      · rw [if_pos endList] at read ⊢
        exact read
      rw [if_neg endList] at read ⊢
      simp only [bind, Option.bind_eq_some_iff, Prod.exists] at read
      obtain ⟨c, next, got, check⟩ := read
      split at check
      · cases check
      obtain ⟨parsed, later, equal⟩ := Option.bind_eq_some_iff.mp check
      cases parsed with
      | marker => cases equal
      | parsed more extra =>
        cases equal
        simp only [bind, got, Option.bind_some, callMarker, Bool.false_eq_true, ↓reduceIte,
          ih later]
        rfl

private theorem batch_clear (read : batchFrame dir definition tail = some f)
    (active : f ≠ .ordinary .success) : batchFrame dir none tail = some f := by
  obtain ⟨⟨banks,as,calls⟩,rest,rfl,wire⟩ := (batch_shape read).resolve_left active
  obtain ⟨same, bindings, more, later⟩ := read_records wire
  dsimp only at same bindings more later
  subst as banks
  have got := records_clear later
  cases calls with
  | nil => contradiction
  | cons c cs =>
    simp only [batchFrame, ReleaseBatch.read, bind, got, Option.bind_some]
    rfl

private theorem direct_clear {restore : Bool} (read : directFrame dir definition restore tail = some f)
    (active : f ≠ .ordinary .success) : directFrame dir none restore tail = some f := by
  obtain ⟨_, _, _, _, _, off, got⟩ := (direct_shape read).resolve_left active
  simp only [directFrame, bind, got, Option.bind_some, off] at read ⊢
  cases definition with
  | none => exact read
  | some first =>
    cases restore
    · exact read
    contradiction

/-- Definition-relative decoding affects admission, but the physical
    handler and exact argument bytes of every executable frame coincide. -/
theorem routineFrame
    (read : Extensions.reader dir definition loops b tail = some f) (active : f ≠ .ordinary .success) :
    Extensions.reader dir none loops b tail = some f := by
  unfold Extensions.reader at read ⊢
  cases tag : Extensions.opcode b tail <;> rw [tag] at read <;> dsimp only at read ⊢
  case some => exact read
  unfold Extensions.Packing.scan at read ⊢
  split <;> (rename_i layout; rw [layout] at read) <;> try exact read
  dsimp only at read
  unfold Extensions.Alu.scan at read ⊢
  split at read
  · rw [if_pos (by assumption)]
    exact read
  rw [if_neg (by assumption)]
  unfold frame at read ⊢
  by_cases direct : b = 0x5c ∨ b = 0x5e
  · rw [if_pos direct] at read ⊢
    exact direct_clear read active
  rw [if_neg direct] at read ⊢
  by_cases batch : b = 0x5d
  · rw [if_pos batch] at read ⊢
    exact batch_clear read active
  rw [if_neg batch] at read ⊢
  exact read

theorem restore_main (read : Extensions.reader dir definition loops 0x5e tail = some f) :
    definition = none := by
  cases definition with
  | none => rfl
  | some first =>
    change frame dir (some first) loops 0x5e tail = some f at read
    rw [frame, if_pos (.inr rfl)] at read
    contradiction

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
