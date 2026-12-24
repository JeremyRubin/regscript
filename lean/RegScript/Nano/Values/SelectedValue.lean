import RegScript.Nano.Storage.StoreFrame
import RegScript.Nano.Operand.Pair

namespace RegScript.NanoBase.OperandFrame
open BankProgram ReleaseMachine

private theorem slot (b : BankPins n cells) (f : Frame n) (age : Nat) (q : Transfer n)
    (ready : ∀ i,f (b.values i live)=true → (rowValue f (fromPins (b.values i))).length≤520)
    (got : (bankSlot b age).eval f=some q) : (rowValue f q.1).length≤520 := by
  by_cases fit : age<cells
  · simp only [bankSlot,dif_pos fit,Route.eval] at got
    split at got <;> try contradiction
    rename_i live_
    cases got;exact ready ⟨age,fit⟩ live_
  · simp [bankSlot,fit,Route.eval] at got

private theorem inBank (p : Inputs n cells) (f : Frame n) (st : State) (ord : Option Nat) (ok : Holds p f st ord)
    (id : Fin 8) (m : Nat) (q : Transfer n)
    (vals : ∀ b∈st.banks,∀ v∈b.values,v.length≤520) (chosen : (bankSource p id m).eval f=some q) :
    (rowValue f q.1).length≤520 := by
  simp only [bankSource,Route.eval] at chosen
  split at chosen <;> try contradiction
  have installed : (st.banks[id.val]?).isSome=true := (ok.installed id).symm.trans (by assumption)
  obtain ⟨b,found⟩ := Option.isSome_iff_exists.mp installed
  have ready (i : Fin cells) (present : f ((p.bank id).values i live)=true) :
      (rowValue f (fromPins ((p.bank id).values i))).length≤520 := by
    have inside := of_decide_eq_true ((ok.occupied id b found i).symm.trans present)
    rw [ok.payload id b found i inside]
    exact vals b (List.mem_of_getElem? found) _ (List.mem_reverse.mp (List.getElem_mem ..))
  by_cases direct : m≤5
  · rw [if_pos direct] at chosen
    exact slot (p.bank id) f m q ready chosen
  · rw [if_neg direct] at chosen
    simp only [Route.eval] at chosen
    split at chosen <;> try contradiction
    split at chosen <;> try contradiction
    split at chosen <;> try contradiction
    exact slot (p.bank id) f _ q ready chosen

private theorem boundedConstant (f : Frame n) (v : Bytes) (h : v.length≤520) : (rowValue f (constant v)).length≤520 := by
  change (decodeRow 520 (encodeValue 520 v)).length≤520
  rw [decode_encode 520 v h (by omega)];exact h

/-- The physical live length read by an ordinary ALU comes from bounded
registers or occupied bank cells. Selectors for constants and ordinals
also obey the 520-byte value bound. -/
theorem selected_bounded (p : Inputs n cells) (f : Frame n) (st : State) (ord : Option Nat)
    (ok : Holds p f st ord) (registers : ∀ i,(st.registers i).length≤520)
    (vals : ∀ b∈st.banks,∀ v∈b.values,v.length≤520) (q : Transfer n) (chosen : selected p f=some q) :
    (rowValue f q.1).length≤520 := by
  let i := number f p.selector
  change (selector p i).eval f=some q at chosen
  simp only [selector] at chosen
  split at chosen
  · rename_i bound;cases chosen;rw [ok.register];exact registers ⟨i,bound⟩
  · split at chosen
    · cases chosen;exact boundedConstant _ _ (by simp)
    · split at chosen
      · rename_i bound;cases chosen;exact boundedConstant _ _ (by simp; exact Nat.le_trans (RestrictedC.zeroLength_bound _) (by decide))
      · split at chosen
        · simp only [Route.eval] at chosen;split at chosen <;> try contradiction
          cases chosen;rw [ordinal_eq];simp
        · split at chosen <;> try contradiction
          exact inBank p f st ord ok _ _ _ vals chosen

theorem selected_fits (bs cs : Nat) (short : 8≤bs) (st : State) (f : Frame (StoreFrame.size bs cs)) (ord : Option Nat)
    (live : StoreHolds (StoreFrame.store bs cs) f st) (fits : StoreFrame.fits bs cs st)
    (ordinal : (if f (StoreFrame.ordinalPresent bs cs) then some (number f (StoreFrame.ordinal bs cs)) else none)=ord)
    (tag : Fin 16) (q : Transfer (StoreFrame.size bs cs))
    (selected_ : selected ((StoreFrame.store bs cs).reader short (StoreFrame.instructionByte bs cs tag)
      (StoreFrame.ordinalPresent bs cs) (StoreFrame.ordinal bs cs)) f=some q) : (rowValue f q.1).length≤520 := by
  simp only [StoreFrame.fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,forall_const] at fits
  apply selected_bounded _ f st ord (live.reader _ short _ _ _ ord ordinal) fits.1.2 _ q selected_
  intro b member v inside
  have shape := fits.2 b member
  simp only [StoreFrame.validBank,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at shape
  exact shape.2 v inside

end RegScript.NanoBase.OperandFrame
