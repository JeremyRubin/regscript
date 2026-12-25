import WalkExecAllBankModel

/-! Relate the committed scanner result to the instruction stream at
  handler entry. The ID byte precedes any indexed operands. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay.BankSemantics

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open ReleaseControl

inductive Header (kind : UInt8) : Nat → Bytes → Bytes → Prop
  | short {bs} : kind.toNat < 160 → Header kind (kind.toNat%16) bs bs
  | long {bs} (i : UInt8) : 160 ≤ kind.toNat → Header kind i.toNat (i::bs) bs

variable {bindings bs tail rest : Bytes} {b kind : UInt8} {id dst : Nat} {age : Option BankAge}

private theorem body_id {selected : Nat}
    (read : bankBody bindings dst kind.toNat selected tail ReleaseBatch.u32 =
      some (.special (.bank dst kind.toNat id age) rest)) : selected = id := by
  unfold bankBody at read
  split at read
  · cases tail with
    | nil => contradiction
    | cons tag more =>
      simp only [bind, pure, Option.bind] at read
      split at read
      · cases more <;> cases read
        rfl
      split at read
      · cases x : ReleaseBatch.u32 more with
        | none => simp [x] at read
        | some pair =>
          obtain ⟨sel, bs⟩ := pair
          rw [x] at read
          cases y : ReleaseBatch.u32 bs with
          | none => simp [y] at read
          | some pair =>
            obtain ⟨n, rest⟩ := pair
            simp only [y, guard] at read
            split at read <;> cases read
            rfl
      split at read
      · cases x : ReleaseBatch.u32 more with
        | none => simp [x] at read
        | some pair =>
          obtain ⟨distance,after⟩ := pair
          rw [x] at read
          cases read
          rfl
      cases read
      rfl
  cases read
  rfl

theorem fields (dst : b.toNat%16 < 15)
    (read : bankFrame bindings (b.toNat%16) kind.toNat bs =
      some (.special (.bank (b.toNat%16) kind.toNat id age) rest)) :
    ∃ tail, Header kind id bs tail ∧
      bankBody bindings (b.toNat%16) kind.toNat id tail ReleaseBatch.u32 =
        some (.special (.bank (b.toNat%16) kind.toNat id age) rest) := by
  simp only [bankFrame, guard, if_pos dst, bind, pure, Option.bind] at read
  by_cases long : 160 ≤ kind.toNat
  · rw [if_pos long] at read
    cases bs with
    | nil => contradiction
    | cons i tail =>
      change bankBody _ _ _ i.toNat tail _ = _ at read
      have eq := body_id (kind := kind) read
      subst id
      exact ⟨tail, .long i long, read⟩
  rw [if_neg long] at read
  change bankBody _ _ _ (kind.toNat%16) bs _ = _ at read
  have eq := body_id (kind := kind) read
  subst id
  exact ⟨bs, .short (by omega), read⟩

theorem plain (range : 64 ≤ kind.toNat ∧ kind.toNat ≤ 166)
    (read : bankBody bindings dst kind.toNat id tail ReleaseBatch.u32 =
      some (.special (.bank dst kind.toNat id age) rest))
    (other : opcode kind.toNat id ≠ 0 ∧ opcode kind.toNat id ≠ 6) :
    age = none ∧ tail = rest := by
  have simple : ¬ (kind.toNat / 16 = 4 ∨ kind.toNat = 160 ∨ kind.toNat = 166) := by
    intro bad
    have no : kind.toNat ≠ 162 := by omega
    simp only [opcode, front, beq_eq_false_iff_ne.mpr no, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] at other
    split at other <;> omega
  simp only [bankBody, Bool.or_eq_true, decide_eq_true_eq, simple, ↓reduceIte] at read
  cases read
  exact ⟨rfl,rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay.BankSemantics
