import RegScript.ReleaseBankOps

namespace RegScript.CSource.DeclaredBankOps
open ReleaseMachine VM

private theorem bind_run (op : Op α) (k : α → Op β) (s : State) :
    (op >>= k) s = (op s).bind (fun p => k p.1 p.2) := rfl

private theorem fail_run (s : State) : (failure : Op Unit) s = none := rfl

private theorem lift_some (x : α) (s : State) :
    (liftM (some x) : Op α) s = some (x,s) := rfl

private theorem count_run (s : State) (id : Nat) :
    bankCount id s = s.banks[id]?.bind (fun b => some (b.values.length,s)) := by
  simp only [bankCount, bind_run, bank]
  cases s.banks[id]? <;> rfl

private theorem read_register (ord : Option Nat) (r : Nat) (h : r < 15) (s : State) :
    source ord r.toUInt8 s = some (s.registers ⟨r,h⟩,s) := by
  have fits : r.toUInt8.toNat = r := UInt8.toNat_ofNat_of_lt' (by change r < 256; omega)
  simp only [source, fits, h, ↓reduceDIte]
  rfl

/-- An age can inspect a register, but cannot consume or change a bank. -/
theorem age_preserves {ord : Option Nat} {operand : UInt8} {ext a : Nat} {s t : State}
    (h : bankAge ord operand ext s = some (a,t)) : t = s := by
  unfold bankAge at h
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  split at h
  · rw [bind_run, read_register _ _ (by omega)] at h
    simp only [Option.bind_some, bind_run] at h
    unfold guard at h
    split at h <;> cases h
    rfl
  cases ord with
  | none => contradiction
  | some i =>
    rw [bind_run, lift_some, Option.bind_some] at h
    dsimp only at h
    unfold guard at h
    repeat' first | split at h | cases h
    all_goals rfl

/-- Resolving a cursor can update ages, while the live count used by
the early and late write guards stays the same. -/
theorem resolve_banks {ord : Option Nat} {arg : ReleaseControl.BankAge} {a : Nat} {s t : State}
    (h : resolveAge ord arg s = some (a,t)) : t.banks = s.banks := by
  cases arg with
  | indexed operand ext => exact congrArg State.banks (age_preserves h)
  | cursor selector n =>
    have state : (get : Op State) s = some (s,s) := rfl
    simp only [resolveAge, moveCursor, bind_run, state, Option.bind_some] at h
    cases slot : s.ages[(selector-1)/2]? with
    | none => rw [slot] at h; contradiction
    | some old =>
      simp only [slot, lift_some, Option.bind_some, guard] at h
      repeat' first | split at h | cases h
      all_goals rfl

/-- C tests the age before reading or debiting. On the rejected path
the release evaluator discards the balance change along with the state. -/
theorem write_guard (ord : Option Nat) (dst id : Nat) (arg : Option ReleaseControl.BankAge) :
    (do
      guard (dst < 15)
      let n ← bankCount id
      let a ← resolveAge ord (← liftM arg)
      guard (a < n)
      let v ← source ord dst.toUInt8
      debit (units v.length)
      ReleaseMachine.replace id a v) =
    (do
      guard (dst < 15)
      let _ ← bankCount id
      let a ← resolveAge ord (← liftM arg)
      let v ← source ord dst.toUInt8
      debit (units v.length)
      ReleaseMachine.replace id a v : Op Unit) := by
  funext s
  by_cases valid : dst < 15
  · simp only [guard, valid, ↓reduceIte, pure_bind]
    cases arg with
    | none => rfl
    | some arg =>
      simp only [bind_run, count_run, lift_some]
      cases found : s.banks[id]? with
      | none => rfl
      | some target =>
        simp only [Option.bind_some]
        cases ran : resolveAge ord arg s with
        | none => rfl
        | some res =>
          obtain ⟨a,t⟩ := res
          have kept := resolve_banks ran
          simp only [Option.bind_some]
          by_cases fits : a < target.values.length
          · simp only [fits, ↓reduceIte]; rfl
          simp only [fits, ↓reduceIte, read_register _ _ valid, Option.bind_some,
            debit, ReleaseMachine.replace, bind_run, bank, guard]
          split <;> simp [kept, found, fits, fail_run]
  · simp only [guard, valid, ↓reduceIte]; rfl

/-- The short-circuit test also justifies the narrowing cast and both
unsigned subtractions in the argument to deque_store. -/
theorem store_position (age : UInt64) (count : UInt32) (live : age < count.toUInt64) :
    (count - 1 - age.toUInt32).toNat = count.toNat - 1 - age.toNat ∧
    (count - 1 - age.toUInt32) < count := by
  rw [UInt64.lt_iff_toNat_lt, UInt32.toNat_toUInt64] at live
  have narrow : age.toUInt32.toNat = age.toNat := by
    rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (Nat.lt_trans live count.toNat_lt)]
  have one : (1 : UInt32) ≤ count := by
    rw [UInt32.le_iff_toNat_le]
    change 1 ≤ count.toNat
    omega
  have pred : (count - 1).toNat = count.toNat - 1 := by
    rw [UInt32.toNat_sub_of_le _ _ one]
    rfl
  have room : age.toUInt32 ≤ count - 1 := by rw [UInt32.le_iff_toNat_le, pred, narrow]; omega
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_sub_of_le _ _ room, pred, narrow]
  omega

end RegScript.CSource.DeclaredBankOps
