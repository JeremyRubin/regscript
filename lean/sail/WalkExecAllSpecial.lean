import WalkExecAllRecords

/-! The release decoder picks the physical handler, the argument
  bytes, and the operation to perform on return. These facts are
  independent of the values read during execution. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

variable {dir : ReleaseControl.Directory} {pos loops fuel fee : Nat} {id arity b kind : UInt8}
  {tail next rest bs program : Bytes} {args : List Arg} {more : List Call}
  {atom : ReleaseControl.Atom} {defs : List Routine}

inductive Special (dir : ReleaseControl.Directory) :
    UInt8 → Bytes → ReleaseControl.Atom → Bytes → Prop where
  | call {id arity : UInt8} {bs next rest : Bytes} {args : List Arg}
      {b : UInt8} {atom : ReleaseControl.Atom} :
    (arities dir)[id.toNat]? = some arity →
    readArgs dir.cursorBanks.length arity.toNat bs = some (args,next) →
    AfterRecord dir id args next b atom rest →
    Special dir b (id::bs) atom rest
  | bank {b kind : UInt8} {bs rest : Bytes} {id : Nat} {age : Option BankAge} :
    b.toNat / 16 = 11 → b.toNat % 16 < 15 → 64 ≤ kind.toNat ∧ kind.toNat ≤ 166 →
    bankFrame dir.cursorBanks (b.toNat%16) kind.toNat bs =
      some (.special (.bank (b.toNat%16) kind.toNat id age) rest) →
    Special dir b (kind::bs) (.bank (b.toNat%16) kind.toNat id age) rest

private theorem directWire (form : b = 0x5c ∨ b = 0x5e)
    (read : directFrame dir none (b == 0x5e) tail = some (.special atom rest)) :
    Special dir b tail atom rest := by
  cases tail with
  | nil => simp [directFrame, guard, ReleaseBatch.record] at read
  | cons id bs =>
    simp only [directFrame, Option.isNone_none, Bool.or_true, guard, ↓reduceIte, pure,
      bind, Option.bind_some, ReleaseBatch.record, Option.bind_eq_some_iff, Prod.exists,
      Option.some.injEq, Prod.mk.injEq] at read
    obtain ⟨_, _, ⟨arity, inputs, args, next, parsed, rfl, rfl⟩, _, _, read⟩ := read
    simp only [callMarker, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at read
    obtain ⟨mask, found, done⟩ := read
    cases done
    rcases form with rfl|rfl
    · exact .call inputs parsed .direct
    exact .call inputs parsed (.restore found)

theorem decodeSpecial
    (read : Extensions.reader dir none loops b tail = some (.special atom rest)) :
    Special dir b tail atom rest := by
  rcases CSource.Physical.ActiveWalk.frameShape read with read | bad | ⟨_, _, bad⟩
  all_goals try cases bad
  unfold frame at read
  by_cases form : b = 0x5c ∨ b = 0x5e <;> simp only [form, if_true, if_false] at read
  · exact directWire form read
  by_cases batch : b = 0x5d <;> simp only [batch, if_true, if_false] at read
  · subst b
    rcases batch_shape read with bad|⟨batch, _, eq, wire⟩
    · contradiction
    cases eq
    obtain ⟨_, _, _, _, _, _, rfl, rfl, inputs, parsed, more⟩ := Records.batch wire
    exact .call inputs parsed (.batch more)
  by_cases cond : b = 0x53 <;> simp only [cond, if_true, if_false] at read
  · simp [Option.bind_eq_some_iff] at read
  iterate 8
    split at read
    · simp [bind, Option.bind_eq_some_iff] at read
  rename_i packed
  have family : b.toNat / 16 = 11 := by simpa using packed
  cases tail with
  | nil => contradiction
  | cons kind bs =>
    dsimp only at read
    split at read
    · cases read
    split at read
    · rename_i range
      obtain ⟨id, age, rfl⟩ := bank_shape read
      have dst : b.toNat % 16 < 15 := by
        apply Decidable.byContradiction
        intro bad
        simp [bankFrame, guard, bad, failure] at read
      exact .bank family dst (by simpa using range) read
    simp [bind, Option.bind_eq_some_iff] at read

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
