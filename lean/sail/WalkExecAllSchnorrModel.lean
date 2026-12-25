import WalkExecAllPairModel

/-! BIP340SCHNORR reads the three selectors before consulting the
  current curve. A service failure aborts. Both Boolean replies
  reach the ordinary predicate writer with the same fee. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 1024
set_option maxHeartbeats 250000

abbrev SchnorrOracle := VM.Domain → Bytes → Bytes → Bytes → Option Bool

def schnorrFinish (oracle : SchnorrOracle) (b : UInt8) (st : State)
    (pk sig msg : Bytes) : Option State :=
  let (width, cost) := VM.schnorrParams st.curve
  if pk.length ≠ width ∨ sig.length ≠ 2*width ∨ msg.length ≠ 32 then none
  else if st.remaining < cost then none
  else (oracle st.curve pk sig msg).bind fun valid =>
    writeValue {st with remaining := st.remaining-cost} b (ReleaseWords.predicate valid)

def schnorrResult (oracle : SchnorrOracle) (ord : Option Nat) (b l r q : UInt8)
    (st : State) : Option State :=
  (SourceOp.value st.registers st.banks ord l).bind fun pk =>
  (SourceOp.value st.registers st.banks ord r).bind fun sig =>
  (SourceOp.value st.registers st.banks ord q).bind fun msg =>
    schnorrFinish oracle b st pk sig msg

structure SchnorrEffects (oracle : SchnorrOracle) (effects : ReleaseControl.Effects State) : Prop where
  run : ∀ (ords : List Nat) (pos : Nat) (b l r q : UInt8) (st : State),
    b.toNat/16 = 11 → st.code = [] →
    effects.ordinary ords pos b [36,l,r,q] st = schnorrResult oracle ords.head? b l r q st

private def checkSignature (oracle : SchnorrOracle) (b : UInt8) (d : VM.Domain)
    (pk sig msg : Bytes) : ReleaseMachine.Op Unit := do
  let (width, cost) := VM.schnorrParams d
  guard (pk.length = width ∧ sig.length = 2*width ∧ msg.length = 32)
  ReleaseMachine.debit cost
  ReleaseMachine.write (b.toNat%16) (ReleaseWords.predicate (← liftM (oracle d pk sig msg)))

private theorem schnorrFinish.store (oracle : SchnorrOracle) (b : UInt8) (st : State)
    (pk sig msg : Bytes) (clean : st.code = []) :
    (do
      let (_, u) ← checkSignature oracle b st.curve pk sig msg {st with code := []}
      guard u.code.isEmpty
      return u) = schnorrFinish oracle b st pk sig msg := by
  rcases params : VM.schnorrParams st.curve with ⟨width, cost⟩
  rw [checkSignature, schnorrFinish, params]
  by_cases valid : pk.length = width ∧ sig.length = 2*width ∧ msg.length = 32
  · simp only [guard, if_pos valid, bind, StateT.bind, pure, StateT.pure,
      Option.bind_some, ReleaseMachine.debit]
    rw [if_neg (show ¬(pk.length ≠ width ∨ sig.length ≠ 2*width ∨ msg.length ≠ 32) by omega)]
    by_cases enough : cost ≤ st.remaining
    · rw [if_pos enough, if_neg (Nat.not_lt_of_ge enough)]
      cases oracle st.curve pk sig msg with
      | none => rfl
      | some valid =>
        let paid := {st with remaining := st.remaining-cost}
        have same : {paid with code := []} = paid := by unfold paid; rw [← clean]
        have fits : (ReleaseWords.predicate valid).length ≤ 520 := by
          simp [ReleaseWords.predicate, ReleaseWords.word]
        exact (writeValue.store paid b _ fits).trans
          (congrArg (fun t => writeValue t b (ReleaseWords.predicate valid)) same)
    rw [if_neg enough, if_pos (Nat.lt_of_not_ge enough)]
    rfl
  simp only [guard, valid, ↓reduceIte]
  rw [if_pos (show pk.length ≠ width ∨ sig.length ≠ 2*width ∨ msg.length ≠ 32 by omega)]
  rfl

theorem SchnorrEffects.store (oracle : SchnorrOracle) (ord : Option Nat)
    (b l r q : UInt8) (st : State) (clean : st.code = []) :
    (do
      let (_, u) ← (do
        let pk ← ReleaseWords.operand (ReleaseMachine.effects ord)
        let sig ← ReleaseWords.operand (ReleaseMachine.effects ord)
        let msg ← ReleaseWords.operand (ReleaseMachine.effects ord)
        checkSignature oracle b (← ReleaseMachine.getCurve) pk sig msg :
          ReleaseMachine.Op Unit) {st with code := [l,r,q]}
      guard u.code.isEmpty
      return u) = schnorrResult oracle ord b l r q st := by
  simp only [schnorrResult, bind, StateT.bind, readSelector]
  cases SourceOp.value st.registers st.banks ord l with
  | none => rfl
  | some pk =>
    simp only [Option.map_some, Option.bind_some, readSelector]
    cases SourceOp.value st.registers st.banks ord r with
    | none => rfl
    | some sig =>
      simp only [Option.map_some, Option.bind_some, readSelector]
      cases SourceOp.value st.registers st.banks ord q with
      | none => rfl
      | some msg => exact schnorrFinish.store oracle b st pk sig msg clean

end

run_cmd auditExecution

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
