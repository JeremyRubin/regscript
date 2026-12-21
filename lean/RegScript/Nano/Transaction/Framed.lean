import RegScript.Nano.Transaction.Trace
import RegScript.Nano.Mounted.Located

namespace RegScript.NanoBase.WalkTransaction
open ReleaseMachine CandidateProbe OperandFrame VM

private theorem finish (p : Option (Unit × State)) :
    (do let (_,t) ← p;guard t.code.isEmpty;pure t)=(p.bind (fun v => if v.2.code=[] then some v.2 else none)) := by
  cases p with
  | none => rfl
  | some q => cases q with | mk u t => cases h : t.code <;> simp [h,guard]

/-- Translate a successful metered transition back to a release atom
only after its complete operand frame has been consumed. -/
theorem framedPolicy {left : Option α} {r : α → Unit × State → Prop} {out : α → State → Prop}
    (host : ReleaseMachine.Host) (os : List Nat) (pc : Nat) (h : UInt8) (args : Bytes) (st : State)
    (family : h.toNat/16=11)
    (related : Option.Rel r left (sourcePolicy host os pc (h.toNat%16) {st with code:=args}))
    (step : ∀ g v,sourcePolicy host os pc (h.toNat%16) {st with code:=args}=some v → r g v →
      v.2.code=[] ∧ out g v.2) :
    Option.Rel out left (ordinary host os pc h args st) := by
  rw [←sourceOrdinary_eq]
  change Option.Rel out left (do let (_,t) ← (sourceExecute host os pc h) {st with code:=args};guard t.code.isEmpty;pure t)
  rw [finish]
  simp only [sourceExecute_route,show (ReleaseMachine.family h).val=11 from family,if_true]
  generalize ran : sourcePolicy host os pc (h.toNat%16) {st with code:=args}=res at related ⊢
  cases related with
  | none => exact .none
  | some q =>
    obtain ⟨empty,rep⟩ := step _ _ ran q
    simp only [Option.bind_some,empty,if_true];exact .some rep

theorem locatedResult (host : ReleaseMachine.Host) (os : List Nat) (offset dest : Nat) (st : State) (dst : Option (Fin 15))
    (v : Unit × State) (b c : Nat) (room : st.remaining<2^32) (fit : StoreFrame.fits b c st)
    (ran : sourcePolicy host os offset dest {st with code:=locatedArgs dst}=some v) :
    v.2.code=[] ∧ v.2.remaining<2^32 ∧ StoreFrame.fits b c v.2 ∧ v.2.stream=st.stream ∧ v.2.curve=st.curve := by
  rw [located_source host os offset dest _ dst [] (by simp)] at ran
  split at ran <;> try contradiction
  obtain ⟨value,_,step⟩ := Option.bind_eq_some_iff.mp ran
  split at step <;> try contradiction
  cases step
  cases dst with
  | none => exact ⟨rfl,by change st.remaining-units host.mainSize<2^32;omega,fit,rfl,rfl⟩
  | some i =>
    refine ⟨rfl,by change st.remaining-units host.mainSize<2^32;omega,?_,rfl,rfl⟩
    simp only [StoreFrame.fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,forall_const] at fit ⊢
    refine ⟨⟨fit.1.1,?_⟩,fit.2⟩
    intro j;change (if j.val=i.val then bigEndian value 4 else st.registers j).length≤520
    split
    · simp [bigEndian]
    · exact fit.1.2 j

end RegScript.NanoBase.WalkTransaction
