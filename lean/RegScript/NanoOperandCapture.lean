import RegScript.NanoWalkValue
import RegScript.NanoOperandReadProof

set_option maxRecDepth 8192

namespace RegScript.NanoBase.OperandFrame
open ControlBranch CandidateProbe ReleaseMachine

/-- All input rows that the transfer may read, independent of its
numeric debit. A meter can change its own lanes while keeping these
four sources intact. -/
structure PayloadSame (p : Inputs n cells) (f g : Frame n) : Prop where
  regs : ∀ i j,g (p.register i j)=f (p.register i j)
  slots : ∀ i k j,g ((p.bank i).values k j)=f ((p.bank i).values k j)
  ordinal : ∀ i,g (p.ordinal i)=f (p.ordinal i)

private theorem bankSlotSame (b : BankPins n cells) (age : Nat) (f g : Frame n) (q : Transfer n)
    (found : (bankSlot b age).eval f=some q) (pins : ∀ i j,g (b.values i j)=f (b.values i j)) :
    (∀ j,(q.1 j).read g=(q.1 j).read f) ∧ q.2.toNat≤128 := by
  unfold bankSlot at found
  split at found
  · simp only [Route.eval] at found
    split at found <;> try contradiction
    split at found <;> try contradiction
    cases found;refine ⟨fun j => pins _ j,?_⟩
    let size := number f (rowSize (b.values ⟨age,by assumption⟩))
    have cap : size<1024 := (bits _).isLt
    have short : VM.units size≤128 := by unfold VM.units;omega
    change (VM.units size)%2^64≤128
    rw [Nat.mod_eq_of_lt (by omega)];exact short
  · contradiction

private theorem bankSame (p : Inputs n cells) (id : Fin 8) (mode : Nat) (f g : Frame n) (q : Transfer n)
    (found : (bankSource p id mode).eval f=some q) (pins : PayloadSame p f g) :
    (∀ j,(q.1 j).read g=(q.1 j).read f) ∧ q.2.toNat≤128 := by
  simp only [bankSource,Route.eval] at found
  split at found <;> try contradiction
  split at found
  · exact bankSlotSame _ _ _ _ _ found (pins.slots id)
  · simp only [Route.eval] at found
    split at found <;> try contradiction
    split at found <;> try contradiction
    split at found <;> try contradiction
    exact bankSlotSame _ _ _ _ _ found (pins.slots id)

theorem selected_same (p : Inputs n cells) (sel : Nat) (f g : Frame n) (q : Transfer n)
    (found : (selector p sel).eval f=some q) (pins : PayloadSame p f g) :
    (∀ j,(q.1 j).read g=(q.1 j).read f) ∧ q.2.toNat≤128 := by
  unfold selector at found
  split at found
  · cases found;exact ⟨pins.regs _,by change 0≤128;decide⟩
  split at found
  · cases found;exact ⟨fun _ => rfl,by change 0≤128;decide⟩
  split at found
  · cases found;exact ⟨fun _ => rfl,by change 0≤128;decide⟩
  split at found
  · simp only [Route.eval] at found
    split at found <;> try contradiction
    cases found;refine ⟨?_,by change 0≤128;decide⟩;intro j;dsimp only [ordinalRow];split
    · exact pins.ordinal _
    · rfl
  split at found
  · exact bankSame _ _ _ _ _ _ found pins
  · contradiction

end RegScript.NanoBase.OperandFrame

namespace RegScript.NanoBase.WalkValue
open ControlBranch CandidateProbe ReleaseMachine OperandFrame

/-- Read the live selector, charge its transfer, and materialize the
input row before running an arbitrary physical continuation. The charge
may modify both the live budget and meter scratch. -/
theorem source_capture (store : Layout (StoreFrame.size bs cs) m) (row : Layout Width m)
    (short : 8≤bs) (fee : Nat → Body m) (sel : Nat) (next : Plan m) (f : Frame m) (off : before store row)
    (preserved : ∀ v g,run (fee v) f=some g → PayloadSame (ArithmeticCall.args bs cs short).left (store.get f) (store.get g)) :
    eval (source store row short fee sel next) f=
      ((selector (ArithmeticCall.args bs cs short).left sel).eval (store.get f)).bind (fun q =>
        (run (fee q.2.toNat) f).bind (fun g => eval next (row.put g (fun i => (q.1 i).read (store.get f))))) := by
  rw [source,route_eq]
  cases found : (selector (ArithmeticCall.args bs cs short).left sel).eval (store.get f) with
  | none => rfl
  | some q =>
    simp only [Option.bind_some]
    change (run (fee q.2.toNat) f).bind _=_
    cases metered : run (fee q.2.toNat) f with
    | none => rfl
    | some g =>
      dsimp only [Option.bind_some]
      change (run (store.load row q.1 (List.finRange Width)) g).bind _=_
      rw [Layout.load_all _ _ off]
      exact congrArg (fun v => eval next (row.put g v)) (funext (selected_same _ _ _ _ _ found (preserved _ _ metered)).1)

end RegScript.NanoBase.WalkValue
