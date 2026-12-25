import WalkExecAllArgBankEffects

/-! The argument effects can move cursors, write values, and consume
  budget. None reads the input stream or dispatches another instruction.
  The result applies at every destination index. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseMachine

variable {effects : ReleaseBatch.Effects State} {banks xs : Bytes}
  {st middle final : State} {index value selector n : Nat} {args : List Arg} {arg : Arg}

structure ArgProgress (st final : State) : Prop where
  remaining : final.remaining ≤ st.remaining
  stream : final.stream = st.stream
  code : final.code = st.code
  curve : final.curve = st.curve
  cache : final.cache = st.cache
  dispatched : final.dispatched = st.dispatched
  hashCalls : final.hashCalls = st.hashCalls
  hashBlocks : final.hashBlocks = st.hashBlocks

theorem ArgProgress.trans (earlier : ArgProgress st middle) (later : ArgProgress middle final) :
    ArgProgress st final :=
  ⟨Nat.le_trans later.remaining earlier.remaining, later.stream.trans earlier.stream,
    later.code.trans earlier.code, later.curve.trans earlier.curve, later.cache.trans earlier.cache,
    later.dispatched.trans earlier.dispatched, later.hashCalls.trans earlier.hashCalls,
    later.hashBlocks.trans earlier.hashBlocks⟩

private theorem ArgProgress.move (h : moveCursor selector n st = some (value,final)) :
    ArgProgress st final := by
  cases read : st.ages[(selector-1)/2]? with
  | none =>
    simp only [moveCursor, bind, StateT.bind,
      show (MonadState.get : ReleaseMachine.Op State) st = some (st,st) from rfl,
      Option.bind_some, read] at h
    contradiction
  | some prev =>
    rw [BankOp.Cursor.move read n] at h
    dsimp only at h
    split at h <;> cases h
    exact ⟨Nat.le_refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem ArgProgress.write (model : BankArgEffects effects)
    (h : effects.write index xs st = some final) : ArgProgress st final := by
  rw [model.write, ReleaseMachine.write] at h
  split at h
  · cases read : st.banks[0]? with
    | none => simp [ReleaseMachine.push, ReleaseMachine.bank, bind, StateT.bind, read] at h
    | some b =>
      simp only [ReleaseMachine.push, ReleaseMachine.bank, bind, StateT.bind, read, Option.bind_some,
        pure] at h
      cases room : BankStorage.push b.shape false xs b.values with
      | none => rw [room] at h; contradiction
      | some ys =>
        rw [room] at h
        change some {st with banks := st.banks.set 0 {b with values := ys}} = some final at h
        cases h
        exact ⟨Nat.le_refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  by_cases valid : index < 15 ∧ xs.length ≤ 520
  · rw [guard, if_pos valid] at h
    change some {st with registers := fun r => if r.val = index then xs else st.registers r} =
      some final at h
    cases h
    exact ⟨Nat.le_refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [guard, if_neg valid] at h
  contradiction

private theorem ArgProgress.debit (model : BankArgEffects effects)
    (h : effects.debit n st = some final) : ArgProgress st final := by
  rw [model.debit, ReleaseMachine.debit] at h
  split at h <;> cases h
  exact ⟨Nat.sub_le _ _,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem BankArgEffects.one (model : BankArgEffects effects)
    (success : ReleaseBatch.load effects banks index st arg = some final) :
    ArgProgress st final := by
  cases arg with
  | literal =>
    simp only [ReleaseBatch.load, bind, Option.bind_some, Option.bind_eq_some_iff] at success
    obtain ⟨_,fee,write⟩ := success
    exact (ArgProgress.debit model fee).trans (ArgProgress.write model write)
  | fromBank selector n =>
    simp only [ReleaseBatch.load, bind, pure, Option.bind_some, Option.bind_eq_some_iff,
      model.move] at success
    obtain ⟨_,_,⟨age,next⟩,moved,_,_,_,fee,write⟩ := success
    exact (ArgProgress.move moved).trans
      ((ArgProgress.debit model fee).trans (ArgProgress.write model write))

theorem BankArgEffects.progress (model : BankArgEffects effects)
    (success : loadArgs effects banks args index st = some final) :
    ArgProgress st final := by
  induction args generalizing st index with
  | nil =>
    cases success
    exact ⟨Nat.le_refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | cons arg args ih =>
    simp only [loadArgs, bind, Option.bind_eq_some_iff] at success
    obtain ⟨step,head,tail⟩ := success
    exact (model.one head).trans (ih tail)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
