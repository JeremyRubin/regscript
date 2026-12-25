import WalkExecAllArithModel

/-! MUL carries the high destination in the kind byte. MULADD reads
  an extra destination byte. Both resolve every input before writing
  the high and low words in order, including two pushes to bank zero. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def productWrite (st : State) (b high : UInt8) (cost total : Nat) : Option State :=
  (writeValue {st with remaining := st.remaining-cost} high
    (ReleaseWords.word (total / 2^64))).bind fun middle =>
      writeValue middle b (ReleaseWords.word total)

structure ProductEffects (effects : ReleaseControl.Effects State) : Prop where
  mul : ∀ (ords : List Nat) (pos : Nat) (b high l r : UInt8) (st : State),
    b.toNat / 16 = 11 → (176 ≤ high.toNat ∧ high.toNat ≤ 191) → st.code = [] →
    effects.ordinary ords pos b [high,l,r] st =
      if st.remaining < 1 then none else
      (number st ords.head? l).bind fun x =>
      (number st ords.head? r).bind fun y =>
        productWrite st b high 1 (x.toNat*y.toNat)
  muladd : ∀ (ords : List Nat) (pos : Nat) (b high l r c d : UInt8) (st : State),
    b.toNat / 16 = 11 → st.code = [] →
    effects.ordinary ords pos b [12,high,l,r,c,d] st =
      if 16 ≤ high.toNat ∨ st.remaining < 2 then none else
      (number st ords.head? l).bind fun x =>
      (number st ords.head? r).bind fun y =>
      (number st ords.head? c).bind fun z =>
      (number st ords.head? d).bind fun w =>
        productWrite st b high 2 (x.toNat*y.toNat+z.toNat+w.toNat)

/-- An intermediate destination write has no end-of-instruction guard. -/
theorem writeValue.run (st : State) (b : UInt8) (xs : Bytes) (fits : xs.length ≤ 520) :
    ReleaseMachine.write (b.toNat%16) xs st = (writeValue st b xs).map fun u => ((),u) := by
  unfold writeValue
  split
  · rename_i dst
    rw [dst]
    unfold ReleaseMachine.write pushHead
    cases bs : st.banks with
    | nil => simp [ReleaseMachine.push, ReleaseMachine.bank, bs, bind, StateT.bind]
    | cons bank banks =>
      have empty (v : State) : (liftM (none : Option (List Bytes)) :
          ReleaseMachine.Op (List Bytes)) v = none := rfl
      by_cases space : bank.values.length < bank.shape.capacity <;>
        cases accepts : bank.shape.accepts xs <;>
        simp [ReleaseMachine.push, ReleaseMachine.bank, ReleaseMachine.setBank, bs,
          BankStorage.push, space, accepts, empty, guard, failure, pure, bind, StateT.bind]
      change some ((), {st with banks := st.banks.set 0 {bank with values := bank.values ++ [xs]}}) = _
      rw [bs]
      rfl
  have small : b.toNat%16 < 15 := by omega
  simp [ReleaseMachine.write, Nat.ne_of_lt small, small, fits, guard, pure]
  rfl

theorem writeValue.code {st u : State} {b : UInt8} {xs : Bytes}
    (stored : writeValue st b xs = some u) : u.code = st.code := by
  unfold writeValue at stored
  split at stored
  · unfold pushHead at stored
    split at stored
    · contradiction
    split at stored <;> cases stored
    rfl
  cases stored
  rfl

private theorem productWrite.store (st : State) (b high : UInt8) (cost total : Nat)
    (clean : st.code = []) :
    (do
      let (_, mid) ← ReleaseMachine.write (high.toNat%16) (ReleaseWords.word (total / 2^64))
        {st with remaining := st.remaining-cost, code := []}
      let (_, u) ← ReleaseMachine.write (b.toNat%16) (ReleaseWords.word total) mid
      guard u.code.isEmpty
      return u) = productWrite st b high cost total := by
  let charged := {st with remaining := st.remaining-cost}
  have same : {st with remaining := st.remaining-cost, code := []} = charged := by
    unfold charged
    rw [← clean]
  rw [same, writeValue.run _ _ _ (by simp [ReleaseWords.word]), productWrite]
  cases first : writeValue charged high (ReleaseWords.word (total / 2^64)) with
  | none => rfl
  | some mid =>
    have empty : mid.code = [] := (writeValue.code first).trans clean
    have id : {mid with code := []} = mid := by rw [← empty]
    have second := writeValue.store mid b (ReleaseWords.word total) (by simp [ReleaseWords.word])
    rw [id] at second
    exact second

private theorem number.charged (st : State) (ord : Option Nat) (sel : UInt8) (rest : Bytes)
    (cost : Nat) :
    ReleaseWords.readNumber (ReleaseMachine.effects ord)
        {st with code := sel::rest, remaining := st.remaining-cost} =
      (number st ord sel).map fun x => (x, {st with code := rest, remaining := st.remaining-cost}) :=
  number.read {st with remaining := st.remaining-cost} ord sel rest

theorem ProductEffects.mulStore (ords : List Nat) (b high l r : UInt8) (st : State)
    (clean : st.code = []) :
    (do
      let (_, u) ← (do
        ReleaseMachine.debit 1
        let x ← ReleaseWords.readNumber (ReleaseMachine.effects ords.head?)
        let y ← ReleaseWords.readNumber (ReleaseMachine.effects ords.head?)
        ReleaseMachine.write (high.toNat%16) (ReleaseWords.word (x.toNat*y.toNat / 2^64))
        ReleaseMachine.write (b.toNat%16) (ReleaseWords.word (x.toNat*y.toNat)) :
          ReleaseMachine.Op Unit) {st with code := [l,r]}
      guard u.code.isEmpty
      return u) =
      if st.remaining < 1 then none else
      (number st ords.head? l).bind fun x =>
      (number st ords.head? r).bind fun y =>
        productWrite st b high 1 (x.toNat*y.toNat) := by
  split
  · simp only [bind, StateT.bind, ReleaseMachine.debit, if_neg (show ¬1 ≤ st.remaining by omega),
      Option.bind_none]
  simp only [bind, StateT.bind, ReleaseMachine.debit, if_pos (show 1 ≤ st.remaining by omega),
    Option.bind_some, number.charged, Option.map_eq_bind, Option.bind_assoc, Function.comp_def]
  apply congrArg (Option.bind (number st ords.head? l))
  funext x
  apply congrArg (Option.bind (number st ords.head? r))
  funext y
  exact productWrite.store st b high 1 (x.toNat*y.toNat) clean

theorem ProductEffects.muladdStore (ords : List Nat) (b high l r c d : UInt8) (st : State)
    (clean : st.code = []) :
    (do
      let (_, u) ← (do
        let dst ← ReleaseMachine.codeByte
        guard (dst < 16)
        ReleaseMachine.debit 2
        let x ← ReleaseWords.readNumber (ReleaseMachine.effects ords.head?)
        let y ← ReleaseWords.readNumber (ReleaseMachine.effects ords.head?)
        let z ← ReleaseWords.readNumber (ReleaseMachine.effects ords.head?)
        let w ← ReleaseWords.readNumber (ReleaseMachine.effects ords.head?)
        let total := x.toNat*y.toNat+z.toNat+w.toNat
        ReleaseMachine.write dst.toNat (ReleaseWords.word (total / 2^64))
        ReleaseMachine.write (b.toNat%16) (ReleaseWords.word total) :
          ReleaseMachine.Op Unit) {st with code := [high,l,r,c,d]}
      guard u.code.isEmpty
      return u) =
      if 16 ≤ high.toNat ∨ st.remaining < 2 then none else
      (number st ords.head? l).bind fun x =>
      (number st ords.head? r).bind fun y =>
      (number st ords.head? c).bind fun z =>
      (number st ords.head? d).bind fun w =>
        productWrite st b high 2 (x.toNat*y.toNat+z.toNat+w.toNat) := by
  by_cases dst : high < 16
  · have small : high.toNat < 16 := dst
    by_cases funded : 2 ≤ st.remaining
    · rw [if_neg (by omega)]
      simp only [bind, StateT.bind, ReleaseMachine.codeByte, pure, Option.bind_some, guard, dst,
        ↓reduceIte, StateT.pure, ReleaseMachine.debit, funded, number.charged, Option.map_eq_bind,
        Option.bind_assoc, Function.comp_def]
      apply congrArg (Option.bind (number st ords.head? l))
      funext x
      apply congrArg (Option.bind (number st ords.head? r))
      funext y
      apply congrArg (Option.bind (number st ords.head? c))
      funext z
      apply congrArg (Option.bind (number st ords.head? d))
      funext w
      have stored := productWrite.store st b high 2 (x.toNat*y.toNat+z.toNat+w.toNat) clean
      rw [Nat.mod_eq_of_lt small] at stored
      exact stored
    rw [if_pos (by omega)]
    simp only [bind, StateT.bind, ReleaseMachine.codeByte, pure, Option.bind_some, guard, dst,
      ↓reduceIte, StateT.pure, ReleaseMachine.debit, funded, Option.bind_none]
  have bad : ¬ high.toNat < 16 := dst
  rw [if_pos (Or.inl (Nat.le_of_not_lt bad))]
  simp only [bind, StateT.bind, ReleaseMachine.codeByte, pure, Option.bind_some, guard, dst,
    ↓reduceIte, failure, StateT.failure, Option.bind_none]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
