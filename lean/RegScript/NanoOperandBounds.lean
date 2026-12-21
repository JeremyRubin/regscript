import RegScript.Nano.Storage.StoreFrame

namespace RegScript.NanoBase.OperandFrame
open ReleaseMachine

private theorem getLift (x : Option α) (st : State) :
    (liftM x : Op α) st=x.map (fun v => (v,st)) := by cases x <;> rfl
private theorem getPure (x : α) (st : State) : (pure x : Op α) st=some (x,st) := rfl
private theorem getGuard (p : Prop) [Decidable p] (st : State) :
    (guard p : Op Unit) st=if p then some ((),st) else none := by by_cases ok : p <;> simp [guard,ok] <;> rfl

private theorem readBound (st : State) (valid : StoreFrame.fits bs cs st) (id age : Nat)
    (v : Bytes) (t : State) (got : readBank id age st=some (v,t)) : v.length≤520 ∧ t={st with remaining:=t.remaining} := by
  have bankStep : bank id st=(st.banks[id]?).map (fun b => (b,st)) := by cases h : st.banks[id]? <;> simp [bank,h]
  simp only [readBank,peek,bind,StateT.bind,bankStep] at got
  cases selected : st.banks[id]? with
  | none => simp [selected] at got
  | some b =>
    rw [selected] at got
    simp only [Option.map_some,Option.bind_some] at got
    cases seen : BankStorage.peek b.values age with
    | none => simp [seen,getLift] at got
    | some x =>
      simp only [seen,getLift,Option.map_some,Option.bind_some] at got
      simp only [debit] at got
      split at got <;> simp_all only [Option.bind_none,Option.bind_some,reduceCtorEq,getPure,Option.some.injEq,Prod.mk.injEq]
      obtain ⟨rfl,rfl⟩ := got
      simp only [StoreFrame.fits,StoreFrame.validBank,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at valid
      have bmem : b∈st.banks := List.mem_of_getElem? selected
      have xmem : x∈b.values.reverse := List.mem_of_getElem? seen
      exact ⟨(valid.2 b bmem).2 x (List.mem_reverse.mp xmem),rfl⟩

/-- Any successful register, literal, ordinal or bank selector supplies
at most one complete machine value. Only fuel can change. -/
theorem sourceResult (st : State) (valid : StoreFrame.fits bs cs st) (ord : Option Nat)
    (sel : UInt8) (v : Bytes) (t : State) (got : ReleaseMachine.source ord sel st=some (v,t)) : v.length≤520 ∧ t={st with remaining:=t.remaining} := by
  unfold ReleaseMachine.source at got
  dsimp only at got
  split at got
  · rename_i index
    change some (st.registers ⟨sel.toNat,index⟩,st)=some (v,t) at got
    cases got
    simp only [StoreFrame.fits,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at valid
    exact ⟨valid.1.2 _ (List.mem_finRange _),rfl⟩
  split at got
  · cases got;simp
  split at got
  · cases got;simp;omega
  split at got
  · cases ord <;> cases got;simp
  · simp only [getGuard,bind,StateT.bind] at got
    split at got <;> try contradiction
    simp only [Option.bind_some] at got
    split at got
    · exact readBound st valid _ _ v t got
    · cases ord with
      | none => contradiction
      | some n =>
        let id := (sel.toNat-64)/8
        change ((bank id st).bind (fun q => ((guard (n<q.1.values.length) : Op Unit) q.2).bind
          (fun z => readBank id (if sel.toNat%8=6 then n else q.1.values.length-1-n) z.2)))=some (v,t) at got
        cases found : st.banks[id]? with
        | none => simp [bank,found] at got
        | some b =>
          have chosen : bank id st=some (b,st) := by simp [bank,found]
          rw [chosen,Option.bind_some,getGuard] at got
          split at got <;> try contradiction
          exact readBound st valid _ _ v t got

end RegScript.NanoBase.OperandFrame
