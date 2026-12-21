import RegScript.Nano.Mounted.BankChange

set_option maxRecDepth 8192
set_option maxHeartbeats 550000
namespace RegScript.NanoBase.MountedTrace
open OperandFrame CandidateProbe TapeRefinement TapeWalk ControlBranch PresentedExecution ReleaseMachine

theorem thenStep {x : Option α} {y : Option β} (rel : Option.Rel r x y) (left : α → Option γ) (right : β → Option δ)
    (next : ∀ a b,x=some a → y=some b → r a b → Option.Rel q (left a) (right b)) :
    Option.Rel q (x.bind left) (y.bind right) := by
  cases rel with
  | none => exact .none
  | some ok => exact next _ _ rfl rfl ok

theorem rowBounds (bs cs id : Nat) (st : ReleaseMachine.State) (fit : StoreFrame.fits bs cs st) (v : Bank)
    (has : st.banks[id]?=some v) (x : Bytes) (present : x∈v.values) : x.length≤520 := by
  obtain ⟨ix,eq⟩ := List.getElem?_eq_some_iff.mp has
  have seen : v∈st.banks := eq ▸ List.getElem_mem ix
  simp only [StoreFrame.fits,Bool.and_eq_true,List.all_eq_true] at fit
  have valid := fit.2 v seen
  simp only [StoreFrame.validBank,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at valid
  exact valid.2 x present

theorem scratchFree (state : Layout (StoreFrame.size bs cs) m) (id : Fin bs) (row : Layout Width m)
    (away : before row state) (k : Fin Width) : StoreFrame.unrelated ((StoreFrame.store bs cs).embed state) id (row.pin k) := by
  refine ⟨fun _ => ?_,?_,fun _ => ?_⟩ <;> simp [MachineStore.embed,BankRegion.embed,embedding,away k]

theorem seqStep (p q : Plan m) (f : Frame m) : eval (p.seq q) f=(eval p f).bind (eval q) := rfl

theorem copiedValue (state : Layout (StoreFrame.size bs cs) m) (id : Fin bs) (ix : Fin cs) (f : Frame m)
    (st : ReleaseMachine.State) (v : Bank) (x : Bytes) (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st)
    (has : st.banks[id.val]?=some v) (val : BankStorage.peek v.values ix.val=some x) :
    BankProgram.decodeRow 520 ((state.inside ((StoreFrame.bank id cs).slots ix)).get f)=x := by
  obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp val
  exact (rep.value id v has ix (by simpa using inside)).trans eq

end RegScript.NanoBase.MountedTrace
