import WalkExecAllPairModel
import RegScript.ReleasePolicy

/-! BIP340SCHNORR charges for the callback and compares its verdict
  with a register word or literal. A match leaves all cells intact. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 1024
set_option maxHeartbeats 250000

abbrev SchnorrOracle := VM.Domain → Bytes → Bytes → Bytes → Option Bool

def matchesVerdict (st : State) (dst : Nat) (valid : Bool) : Bool :=
  if h : dst < 14 then st.registers ⟨dst, by omega⟩ == ReleaseWords.predicate valid
  else dst == 14 + valid.toNat

def signatureCheck (st : State) (b : UInt8) (cost : Nat) (reply : Option Bool) : Option State :=
  reply.bind fun valid =>
    if matchesVerdict st (b.toNat%16) valid then some {st with remaining := st.remaining-cost}
    else none

def schnorrFinish (oracle : SchnorrOracle) (b : UInt8) (st : State)
    (pk sig msg : Bytes) : Option State :=
  let (width, cost) := VM.schnorrParams st.curve
  if pk.length ≠ width ∨ sig.length ≠ 2*width ∨ msg.length ≠ 32 then none
  else if st.remaining < cost then none
  else signatureCheck st b cost (oracle st.curve pk sig msg)

def schnorrResult (oracle : SchnorrOracle) (ord : Option Nat) (b l r q : UInt8)
    (st : State) : Option State :=
  (SourceOp.value st.registers st.banks ord l).bind fun pk =>
  (SourceOp.value st.registers st.banks ord r).bind fun sig =>
  (SourceOp.value st.registers st.banks ord q).bind fun msg =>
    schnorrFinish oracle b st pk sig msg

structure SchnorrEffects (oracle : SchnorrOracle) (effects : ReleaseControl.Effects State) : Prop where
  run : ∀ (ords : List Nat) (pos : Nat) (b l r q : UInt8) (st : State),
    b.toNat/16 = 11 → st.code = [] →
    effects.ordinary ords pos b [36,l,r,q] st =
      if l < 15 ∧ r < 15 ∧ q < 15 then none else schnorrResult oracle ords.head? b l r q st
  short : ∀ (ords : List Nat) (pos : Nat) (x y : UInt8) (st : State), st.code = [] →
    effects.ordinary ords pos 0x54 [x,y] st =
      schnorrResult oracle ords.head? (0xb0 + x/16) (x%16) (y/16) (y%16) st

theorem SchnorrEffects.invalidShort (oracle : SchnorrOracle) (ord : Option Nat)
    (x y : UInt8) (st : State) (bad : ¬(x%16 < 15 ∧ y/16 < 15 ∧ y%16 < 15)) :
    schnorrResult oracle ord (0xb0 + x/16) (x%16) (y/16) (y%16) st = none := by
  have top : ∀ i : Fin 256, let n := UInt8.ofFin i
      (n%16 < 15 ∨ n%16 = 15) ∧ (n/16 < 15 ∨ n/16 = 15) := by decide +kernel
  have invalid : SourceOp.value st.registers st.banks ord 15 = none := rfl
  have fail : x%16 = 15 ∨ y/16 = 15 ∨ y%16 = 15 := by
    rcases (top x.toFin).1 with l|l
    · rcases (top y.toFin).2 with r|r
      · rcases (top y.toFin).1 with q|q
        · exact (bad ⟨l, r, q⟩).elim
        exact .inr (.inr q)
      exact .inr (.inl r)
    exact .inl l
  rcases fail with a|a|a
  · rw [schnorrResult, a, invalid]; rfl
  · rw [schnorrResult, a, invalid]
    cases SourceOp.value st.registers st.banks ord (x%16) <;> rfl
  rw [schnorrResult, a, invalid]
  cases SourceOp.value st.registers st.banks ord (x%16) <;>
    cases SourceOp.value st.registers st.banks ord (y/16) <;> rfl

private def checkSignature (oracle : SchnorrOracle) (b : UInt8) (d : VM.Domain)
    (pk sig msg : Bytes) : ReleaseMachine.Op Unit := do
  let (width, cost) := VM.schnorrParams d
  guard (pk.length = width ∧ sig.length = 2*width ∧ msg.length = 32)
  ReleaseMachine.finishSignature (b.toNat%16) cost (fun _ => oracle d pk sig msg)

private theorem verdictResult (st : State) (dst : Nat) (valid : Bool) :
    ReleaseMachine.checkVerdict dst valid st =
      if matchesVerdict st dst valid then some ((),st) else none := by
  unfold matchesVerdict
  split <;> rename_i h
  · simp only [ReleaseMachine.register_verdict _ h, beq_iff_eq]
  simp only [ReleaseMachine.checkVerdict, if_neg h, beq_iff_eq, guard]
  split <;> rfl

private theorem schnorrFinish.check (oracle : SchnorrOracle) (b : UInt8) (st : State)
    (pk sig msg : Bytes) (clean : st.code = []) :
    (do
      let (_, u) ← checkSignature oracle b st.curve pk sig msg {st with code := []}
      guard u.code.isEmpty
      return u) = schnorrFinish oracle b st pk sig msg := by
  rcases params : VM.schnorrParams st.curve with ⟨width, cost⟩
  rw [checkSignature, schnorrFinish, params]
  by_cases valid : pk.length = width ∧ sig.length = 2*width ∧ msg.length = 32
  · simp only [guard, if_pos valid, bind, StateT.bind, pure, StateT.pure,
      Option.bind_some, ReleaseMachine.finishSignature, ReleaseMachine.debit]
    rw [if_neg (show ¬(pk.length ≠ width ∨ sig.length ≠ 2*width ∨ msg.length ≠ 32) by omega)]
    by_cases enough : cost ≤ st.remaining
    · rw [if_pos enough, if_neg (Nat.not_lt_of_ge enough)]
      cases oracle st.curve pk sig msg with
      | none => rfl
      | some valid =>
        let paid := {st with remaining := st.remaining-cost}
        change (do
          let (_, u) ← ReleaseMachine.checkVerdict (b.toNat%16) valid {paid with code := []}
          guard u.code.isEmpty
          return u) = (if matchesVerdict st (b.toNat%16) valid then some paid else none)
        rw [verdictResult]
        change (do
          let (_, u) ← (if matchesVerdict st (b.toNat%16) valid then some ((),{paid with code := []}) else none)
          guard u.code.isEmpty
          return u) = _
        split
        · change some {paid with code := []} = some paid
          unfold paid
          rw [← clean]
        · rfl
    rw [if_neg enough, if_pos (Nat.lt_of_not_ge enough)]
    rfl
  simp only [guard, valid, ↓reduceIte]
  rw [if_pos (show pk.length ≠ width ∨ sig.length ≠ 2*width ∨ msg.length ≠ 32 by omega)]
  rfl

theorem SchnorrEffects.check (oracle : SchnorrOracle) (ord : Option Nat)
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
      | some msg => exact schnorrFinish.check oracle b st pk sig msg clean

end

run_cmd auditExecution

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
