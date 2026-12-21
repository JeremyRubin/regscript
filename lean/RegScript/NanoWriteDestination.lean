import RegScript.Nano.Storage.StoreWriteLayout

namespace RegScript.NanoBase.OperandFrame
open ReleaseMachine

theorem stack_chosen (w : WriteInputs m cs) (f : Frame m) (st : State) (rep : WriteHolds w f st) (c : Nat)
    (accepted : (destination w).eval f=some (.stack c)) :
    ∃ b tail,st.banks=b::tail ∧ c=b.values.length ∧ b.values.length<b.shape.capacity := by
  simp only [destination,Route.eval] at accepted
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  split at accepted
  · simp [Route.eval] at accepted
  · cases banks : st.banks with
    | nil =>
      have empty := rep.present
      simp only [banks,List.head?_nil,Option.isSome_none] at empty
      simp [pushAction,Route.eval,empty] at accepted
    | cons b tail =>
      rw [pushAction_eq w f st rep b (by simp [banks])] at accepted
      split at accepted <;> try contradiction
      rename_i ok
      exact ⟨b,tail,rfl,(Destination.stack.inj (Option.some.inj accepted)).symm,ok.2.2⟩

end RegScript.NanoBase.OperandFrame
