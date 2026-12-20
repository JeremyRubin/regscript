import RegScript.ReleaseControl

namespace RegScript.CSource.ReleaseExecHeader
open ReleaseControl (Atom Frame Directory Bytes)

set_option linter.unusedSimpArgs false

/-- Every successful batch frame comes from the original post-kind bytes.
The execution replay can therefore reuse the immutable C payload. -/
theorem bank_not_batch (dst kind : Nat) (args : Bytes) (b : ReleaseBatch.Batch)
    (rest : Bytes) : ReleaseControl.bankFrame dst kind args ≠ some (.special (.batch b) rest) := by
  by_cases dstOk : dst < 15
  · by_cases extended : kind ≥ 0xa0
    all_goals by_cases age : kind / 16 = 4 || (kind = 0xa0 || kind = 166)
    all_goals cases args with
    | nil => simp [ReleaseControl.bankFrame, guard, dstOk, extended, age]
    | cons x xs =>
      cases xs <;> simp [ReleaseControl.bankFrame, guard, dstOk, extended, age, Option.bind_eq_some_iff] <;>
        split <;> simp [Option.bind_eq_some_iff]
  · simp [ReleaseControl.bankFrame, guard, dstOk, failure]

theorem batch_wire (d : Directory) (definition : Bool) (loops : Nat)
    (h : UInt8) (tail rest : Bytes) (b : ReleaseBatch.Batch)
    (got : ReleaseControl.frame d definition loops h tail = some (.special (.batch b) rest)) :
    ReleaseBatch.read d.routines.length d.banks.length (520000-d.bankBytes) (tail.drop 1) =
      some (b,rest) := by
  unfold ReleaseControl.frame at got
  split at got
  · simp [bind, Option.bind_eq_some_iff] at got
  · cases tail with
    | nil => contradiction
    | cons k args =>
      simp only [List.drop_succ_cons, List.drop_zero]
      dsimp only at got
      split at got
      · cases got
      · split at got
        · cases read : ReleaseBatch.read d.routines.length d.banks.length (520000-d.bankBytes) args with
          | none => simp [read, Option.bind_eq_some_iff] at got
          | some q =>
            obtain ⟨x,rr⟩ := q
            simp [read, Option.bind_eq_some_iff] at got
            simp [got.2.1,got.2.2]
        · split at got
          · simp [bind, Option.bind_eq_some_iff] at got
          · split at got
            · exact False.elim (bank_not_batch _ _ _ _ _ got)
            · split at got <;> simp [bind, Option.bind_eq_some_iff] at got

end RegScript.CSource.ReleaseExecHeader
