import RegScript.Nano.Control.ConditionDecision
import RegScript.Nano.Storage.AgeWrites

namespace RegScript.NanoBase.ConditionLoad
open OperandFrame PresentedWalk WalkArithmetic TapeWalk

set_option maxRecDepth 8192

def Free (s : PresentedFrame.Shape) (bs cs w : Nat) (r : Layout k (size s bs cs w)) : Prop :=
  before r (store s bs cs w) ∧ before r (test s bs cs w) ∧ before r (controlField s bs cs w 160 1 (by decide))

private theorem distinct (l : Layout 1 m) (r : Layout k m) (h : before r l) (i : Fin k) : r.pin i≠l.pin 0 := by
  intro eq;have bad := h i;rw [eq,l.read_pin] at bad;contradiction

theorem view (s : PresentedFrame.Shape) (bs cs w pc : Nat) (short : 8≤bs) (arms : Handlers (size s bs cs w))
    (f g : Frame (size s bs cs w)) (ran : run ((PresentedWalk.arms s bs cs w short arms).loadCondition pc) f=some g)
    (r : Layout k (size s bs cs w)) (free : Free s bs cs w r) : r.get g=r.get f := by
  let mid := placed s bs cs w pc f
  rw [conditionRun] at ran
  have flag (i : Fin k) : r.pin i≠condition s bs cs w := by rw [←conditionSlot];exact distinct _ r free.2.2 i
  have held : r.get mid=r.get f := by
    funext i;change ((store s bs cs w).inside _).put f _ (r.pin i)=_
    simp [Layout.put,Layout.inside,free.1 i,Layout.get]
  apply Eq.trans _ held
  exact funext fun i => ConditionFrame.outside bs cs short _ _ _ mid g (before_symm _ _ (test_store s bs cs w)) ran (r.pin i)
    (free.2.1 i) (outside_embedding _ _ r free.1 i) (flag i)

private theorem keptStore (bs cs : Nat) (short : 8≤bs) (machine : Layout (StoreFrame.size bs cs) m)
    (work : Layout ConditionFrame.scratchWidth m) (flag : Fin m) (off : before machine work)
    (flagAway : ∀ j,machine.pin j≠flag) (f g : Frame m) (st : ReleaseMachine.State)
    (rep : StoreHolds (StoreFrame.store bs cs) (machine.get f) st)
    (ran : run (ConditionFrame.body bs cs short machine work flag) f=some g) :
    StoreHolds (StoreFrame.store bs cs) (machine.get g) st := by
  apply StoreFrame.after_counters bs cs (machine.get f) (machine.get g) st rep
  intro j outside
  have clear : (StoreFrame.counters bs cs).localPin j=none := by
    cases c : (StoreFrame.counters bs cs).localPin j with
    | none => rfl
    | some i =>
      have pin := (StoreFrame.counters bs cs).pin_read j i c
      rw [←StoreFrame.counterResult_pin] at pin
      rw [←pin,(StoreFrame.counterResult bs cs).read_pin] at outside;cases outside
  exact ConditionFrame.outside bs cs short machine work flag f g off ran (machine.pin j)
    (off j) (by simp [embedding,machine.read_pin,clear]) (flagAway j)

set_option allowUnsafeReducibility true
attribute [local irreducible] PresentedScan.size StoreFrame.size MeteredCall.Size ConditionFrame.scratchWidth
  PresentedWalk.store PresentedWalk.test PresentedWalk.scanned PresentedWalk.condition

/-- Loading and testing a branch selector leaves the program-wide
cursor words intact, including on the path that writes counters. -/
theorem ages (s : PresentedFrame.Shape) (bs cs w pc : Nat) (short : 8≤bs) (arms : Handlers (size s bs cs w))
    (f g : Frame (size s bs cs w)) (ran : run ((PresentedWalk.arms s bs cs w short arms).loadCondition pc) f=some g) :
    (StoreFrame.ageFile bs cs).get ((store s bs cs w).get g) =
      (StoreFrame.ageFile bs cs).get ((store s bs cs w).get f) := by
  let machine := store s bs cs w
  let work := test s bs cs w
  let mid := placed s bs cs w pc f
  have off := before_symm work machine (test_store s bs cs w)
  rw [conditionRun] at ran
  funext i
  let j := (StoreFrame.ageFile bs cs).pin i
  have flag : machine.pin j ≠ condition s bs cs w := by
    rw [←conditionSlot]
    exact distinct _ machine (before_symm _ _ (controlField_store s bs cs w 160 1 (by decide))) j
  have clear := before_symm _ _ (StoreFrame.age_counters bs cs) i
  have kept := ConditionFrame.outside bs cs short machine work _ mid g off ran (machine.pin j)
    (off j) (by simp [embedding,machine.read_pin,j,clear]) flag
  change g (machine.pin j) = f (machine.pin j)
  rw [kept]
  have safe : (StoreFrame.instructionLayout bs cs 1).localPin j = none :=
    StoreFrame.age_argument bs cs 1 i
  change (machine.inside _).put f _ (machine.pin j) = _
  simp [Layout.put,Layout.inside,machine.read_pin,safe]

theorem values (s : PresentedFrame.Shape) (bs cs w pc : Nat) (short : 8≤bs) (arms : Handlers (size s bs cs w))
    (f g : Frame (size s bs cs w)) (st : ReleaseMachine.State) (os : Option Nat) (held : Ready bs cs ((store s bs cs w).get f) st os)
    (ran : run ((PresentedWalk.arms s bs cs w short arms).loadCondition pc) f=some g) :
    StoreHolds (StoreFrame.store bs cs) ((store s bs cs w).get g) st := by
  let machine := store s bs cs w
  let work := test s bs cs w
  rw [conditionRun] at ran
  have noFlag (j : Fin (StoreFrame.size bs cs)) : machine.pin j≠condition s bs cs w := by
    rw [←conditionSlot];exact distinct _ machine (before_symm _ _ (controlField_store s bs cs w 160 1 (by decide))) j
  exact keptStore bs cs short machine work (condition s bs cs w) (before_symm work machine (test_store s bs cs w)) noFlag
    (placed s bs cs w pc f) g st (loaded s bs cs w pc f st os held).1.store ran

theorem scanned (s : PresentedFrame.Shape) (bs cs w : Nat) : Free s bs cs w (PresentedWalk.scanned s bs cs w) :=
  ⟨scanned_store s bs cs w,scanned_test s bs cs w,scanned_controlField s bs cs w 160 1 _⟩

theorem external (s : PresentedFrame.Shape) (bs cs w : Nat) : Free s bs cs w (extension s bs cs w) :=
  ⟨extension_store s bs cs w,extension_test s bs cs w,before_symm _ _ (controlField_extension s bs cs w 160 1 _)⟩

theorem control (s : PresentedFrame.Shape) (bs cs w off len : Nat) (fit : off+len≤162+8*RoutineDepth.repeatLimit)
    (away : off+len≤160 ∨ 161≤off) : Free s bs cs w (controlField s bs cs w off len fit) :=
  ⟨controlField_store s bs cs w off len fit,controlField_test s bs cs w off len fit,controlField_before s bs cs w off 160 len 1 fit (by decide) away⟩

end RegScript.NanoBase.ConditionLoad
