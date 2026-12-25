import WalkExecAllOrdinaryFields

/-! The scanner accepts named curve IDs zero and one as ordinary
  instructions. An extended CompactSize cannot encode either ID.
  A nonzero width frames six fields even when execution will reject
  its size. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 1024
set_option maxHeartbeats 250000

variable {args rest tail : Bytes} {width id : UInt8} {n : Nat}

private theorem fieldsOfPrefix (wire : args ++ rest = width::tail)
    (size : args.length = 1+n) :
    ∃ fields, args = width::fields ∧ fields.length = n ∧ fields ++ rest = tail := by
  cases args with
  | nil => simp at size; omega
  | cons b fields =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj wire
    exact ⟨fields, rfl, by simp only [List.length_cons] at size; omega, rfl⟩

private theorem namedID (read : VM.readCompact (id::tail) = some (n,rest))
    (small : n ≤ 1) : id = 0 ∨ id = 1 := by
  have size := (Wire.CPolicyFrame.prefix_width id tail rest n read).1
  rw [Wire.compactWidth, if_pos (by omega)] at size
  have tiny : id < 253 := by
    by_cases lt : id < 253
    · exact lt
    unfold Wire.CPolicyFrame.fieldWidth at size
    rw [if_neg lt] at size
    split at size
    · contradiction
    split at size <;> contradiction
  simp [VM.readCompact, tiny] at read
  have : id.toNat = 0 ∨ id.toNat = 1 := by omega
  exact this.imp UInt8.toNat_inj.mp UInt8.toNat_inj.mp

def CurveFields (width : UInt8) (fields : Bytes) :=
  if width = 0 then ∃ id, fields = [id] ∧ (id = 0 ∨ id = 1)
  else fields.length = 6*width.toNat

theorem curveFields (read : ReleaseEffectFields.frame 35 (args ++ rest) =
    some (.op args rest)) : ∃ width fields, args = width::fields ∧ CurveFields width fields := by
  unfold ReleaseEffectFields.frame at read
  rw [if_neg (by decide)] at read
  cases wire : args ++ rest with
  | nil => rw [wire] at read; contradiction
  | cons width bs =>
    rw [wire] at read
    dsimp only at read
    by_cases zero : width = 0
    · subst width
      rw [if_neg (by decide)] at read
      cases compact : VM.readCompact bs with
      | none => rw [compact] at read; contradiction
      | some pair =>
        obtain ⟨n, t⟩ := pair
        rw [compact] at read
        dsimp only [bind, Option.bind_some] at read
        by_cases large : 1 < n
        · rw [if_pos large] at read
          cases read
        rw [if_neg large, Wire.compactWidth, if_pos (by omega)] at read
        obtain ⟨fields, split, size, rfl⟩ := fieldsOfPrefix wire (fixedWidth read)
        obtain ⟨id, rfl⟩ := List.length_eq_one_iff.mp size
        exact ⟨0, [id], split, id, rfl, namedID compact (by omega)⟩
    rw [if_pos zero] at read
    obtain ⟨fields, split, size, _⟩ := fieldsOfPrefix wire (fixedWidth read)
    exact ⟨width, fields, split, by rw [CurveFields, if_neg zero]; exact size⟩

end

run_cmd auditExecution

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
