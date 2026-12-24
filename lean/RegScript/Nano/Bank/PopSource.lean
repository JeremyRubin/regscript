import RegScript.Nano.Bank.PeekSource

namespace RegScript.NanoBase.WalkBank
open ReleaseMachine

def removedValues (v : Bank) (oldest : Bool) := if oldest then v.values.drop 1 else v.values.dropLast

def removed (id : Nat) (v : Bank) (oldest : Bool) (st : State) :=
  {st with banks:=st.banks.set id {v with values:=removedValues v oldest}}

def endAge (v : Bank) (oldest : Bool) := if oldest then v.values.length-1 else 0

theorem pop_end (v : Bank) (oldest : Bool) :
    BankStorage.pop v.values oldest =
      (BankStorage.peek v.values (endAge v oldest)).map (fun x => (x,removedValues v oldest)) := by
  cases oldest
  · change v.values.getLast?.map _=(v.values.reverse[0]?).map _
    rw [←List.head?_eq_getElem?,List.head?_reverse];rfl
  · change v.values.head?.map _=(v.values.reverse[v.values.length-1]?).map _
    by_cases nil : v.values=[]
    · rw [nil];rfl
    · have pos : 0<v.values.length := List.length_pos_iff.mpr nil
      rw [List.getElem?_reverse' (l:=v.values) (j:=0) (show v.values.length-1+0+1=v.values.length by omega),←List.head?_eq_getElem?];rfl

theorem popState (id : Nat) (st : State) (v : Bank) (oldest : Bool) (has : st.banks[id]?=some v) :
    ReleaseMachine.pop id oldest st=
      (BankStorage.peek v.values (endAge v oldest)).map (fun x => (x,removed id v oldest st)) := by
  have first : bank id st=some (v,st) := by simp [bank,has]
  simp only [ReleaseMachine.pop,bind,StateT.bind,first,Option.bind_some,pop_end]
  cases BankStorage.peek v.values (endAge v oldest) <;> rfl

theorem pop_source (id : Nat) (v : Bank) (dst : Fin 15) (st : State) (kind : Nat) (ord : Option Nat)
    (age : Option ReleaseControl.BankAge) (op : (if kind<160 then (kind-64)/16 else kind-160)=if oldest then 4 else 3)
    (has : st.banks[id]?=some v) :
    (bankOp ord dst.val kind id age st).map Prod.snd=
      (BankStorage.peek v.values (endAge v oldest)).bind (fun x => if x.length≤520 then
        (WalkMeter.chargeState st (VM.units x.length) 0).map (fun t => removed id v oldest (recorded dst x t))
      else none) := by
  have count : bankCount id st=some (v.values.length,st) := by
    change ((bank id st).bind fun q => some (q.1.values.length,q.2))=_
    rw [show bank id st=some (v,st) by simp [bank,has]];rfl
  have ordinary : (kind == 0xa2) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro eq
    subst kind
    cases oldest <;> contradiction
  have normal : bankOp ord dst.val kind id age st=(ReleaseMachine.pop id oldest st).bind (fun q =>
      (debit (VM.units q.1.length) q.2).bind fun p => ReleaseMachine.write dst.val q.1 p.2) := by
    cases oldest <;> simp only [Bool.false_eq_true,if_false,if_true] at op ⊢ <;>
      simp only [bankOp,ordinary,Bool.false_and,Bool.false_eq_true,if_false,dst.isLt,guard,if_true,op,bind,StateT.bind,pure,StateT.pure,Option.bind_some,count,decide_true] <;> rfl
  rw [normal,popState _ _ _ _ has]
  cases selected : BankStorage.peek v.values (endAge v oldest) with
  | none => rfl
  | some x =>
    simp only [Option.map_some,Option.bind_some]
    have stage := copied dst x (removed id v oldest st)
    change ((debit (VM.units x.length) (removed id v oldest st)).bind (fun p => ReleaseMachine.write dst.val x p.2)).map Prod.snd=_
    rw [show ((debit (VM.units x.length) (removed id v oldest st)).bind (fun p => ReleaseMachine.write dst.val x p.2))=_ from stage]
    by_cases size : x.length≤520
    · rw [if_pos size,if_pos size]
      unfold WalkMeter.chargeState
      change ((if VM.units x.length≤st.remaining then _ else none).map _).map _=(if VM.units x.length≤st.remaining then _ else none).map _
      by_cases fuel : VM.units x.length≤st.remaining
      · rw [if_pos fuel,if_pos fuel];rfl
      · rw [if_neg fuel,if_neg fuel];rfl
    · rw [if_neg size,if_neg size];rfl

theorem fitRemoved (bs cs id : Nat) (st : State) (v : Bank) (has : st.banks[id]?=some v)
    (fit : OperandFrame.StoreFrame.fits bs cs st) (oldest : Bool) :
    OperandFrame.StoreFrame.fits bs cs (removed id v oldest st) := by
  simp only [OperandFrame.StoreFrame.fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at fit ⊢
  obtain ⟨ix,eq⟩ := List.getElem?_eq_some_iff.mp has
  have seen : v∈st.banks := eq ▸ List.getElem_mem ix
  have valid := fit.2 v seen
  simp only [OperandFrame.StoreFrame.validBank,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at valid
  refine ⟨⟨by simpa [removed] using fit.1.1,fit.1.2⟩,?_⟩
  intro b installed
  rcases List.mem_or_eq_of_mem_set installed with keep|rfl
  · exact fit.2 b keep
  · change OperandFrame.StoreFrame.validBank cs {v with values:=removedValues v oldest}=true
    simp only [OperandFrame.StoreFrame.validBank,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,removedValues]
    cases oldest <;> simp only [Bool.false_eq_true,if_false,if_true,List.length_drop,List.length_dropLast,decide_eq_true_eq]
    · exact ⟨⟨by omega,valid.1.2⟩,fun w h => valid.2 w (v.values.dropLast_sublist.subset h)⟩
    · exact ⟨⟨by omega,valid.1.2⟩,fun w h => valid.2 w (List.mem_of_mem_drop h)⟩

end RegScript.NanoBase.WalkBank
