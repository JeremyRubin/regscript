import RegScript.Nano.Mounted.Selector
import RegScript.Nano.Meter.MeterCharge
set_option maxRecDepth 8192

namespace RegScript.NanoBase.ConditionLoad
open CandidateProbe OperandFrame PresentedWalk WalkArithmetic

private theorem storeFlag (s : PresentedFrame.Shape) (bs cs w : Nat) : (store s bs cs w).localPin (condition s bs cs w)=none := by
  rw [←conditionSlot]
  exact controlField_store s bs cs w 160 1 (by decide) 0

private theorem receipt (bs cs : Nat) (l : Layout (StoreFrame.size bs cs) n) (f : Frame n) (st : ReleaseMachine.State)
    (ord : Option Nat) (hold : Ready bs cs (l.get f) st ord) :
    ExecMeter.unpack (bits ((embedding l (StoreFrame.counters bs cs)).get f))=ExecMeter.ofState st := by
  rw [embedding_get];exact hold.counters

private theorem bodyDecision (bs cs : Nat) (short : 8≤bs) (machine : Layout (StoreFrame.size bs cs) m)
    (work : Layout ConditionFrame.scratchWidth m) (flag : Fin m) (f : Frame m) (st : ReleaseMachine.State)
    (ord : Option Nat) (sel : UInt8) (off : before machine work) (free : machine.localPin flag=none)
    (ready : Ready bs cs (machine.get f) st ord) (budget : st.remaining<2^32)
    (wire : number (machine.get f) (StoreFrame.instructionByte bs cs 1)=sel.toNat) :
    (run (ConditionFrame.body bs cs short machine work flag) f).map (ConditionFrame.observe (machine.inside (StoreFrame.counters bs cs)) flag) =
      (ReleaseMachine.source ord sel st).bind (fun r => (ValueTest.choose sel r.1).map (fun b => (ExecMeter.ofState r.2,b))) := by
  have reader := StoreHolds.reader (StoreFrame.store bs cs) ready.store short (StoreFrame.instructionByte bs cs 1)
    (StoreFrame.ordinalPresent bs cs) (StoreFrame.ordinal bs cs) ord ready.ordinal
  rw [ValueTest.choose_eq]
  exact ConditionFrame.source_eq bs cs short machine work flag f off free st ord sel budget reader wire (receipt bs cs machine f st ord ready)

set_option allowUnsafeReducibility true
attribute [local irreducible] PresentedScan.size StoreFrame.size MeteredCall.Size ConditionFrame.scratchWidth
  PresentedWalk.store PresentedWalk.test PresentedWalk.scanned PresentedWalk.condition

theorem conditionRun (s : PresentedFrame.Shape) (bs cs w : Nat) (short : 8≤bs) (arms : TapeWalk.Handlers (size s bs cs w))
    (f : Frame (size s bs cs w)) (pc : Nat) :
    run ((PresentedWalk.arms s bs cs w short arms).loadCondition pc) f=
      run (ConditionFrame.body bs cs short (store s bs cs w) (test s bs cs w) (condition s bs cs w)) (placed s bs cs w pc f) := by
  change (run (loadByte s bs cs w 1 pc) f).bind _=_
  rw [run_eq,Option.bind_some]

theorem decision (s : PresentedFrame.Shape) (bs cs w : Nat) (short : 8≤bs) (arms : TapeWalk.Handlers (size s bs cs w))
    (f : Frame (size s bs cs w)) (st : ReleaseMachine.State) (ord : Option Nat)
    (ready : Ready bs cs ((store s bs cs w).get f) st ord) (budget : st.remaining<2^32) (pc : Nat) :
    let actual := CandidateProbe.octet f ((pins s bs cs w).bytes pc)
    (run ((PresentedWalk.arms s bs cs w short arms).loadCondition pc) f).map
      (ConditionFrame.observe (counters s bs cs w) (condition s bs cs w)) =
      (ReleaseMachine.source ord actual st).bind (fun r => (ValueTest.choose actual r.1).map (fun b => (ExecMeter.ofState r.2,b))) := by
  have info := loaded s bs cs w pc f st ord ready
  dsimp only
  rw [conditionRun]
  exact bodyDecision bs cs short (store s bs cs w) (test s bs cs w) (condition s bs cs w) (placed s bs cs w pc f)
    st ord (octet f ((pins s bs cs w).bytes pc)) (before_symm _ _ (test_store s bs cs w)) (storeFlag s bs cs w) info.1 budget info.2

end RegScript.NanoBase.ConditionLoad

namespace RegScript.NanoBase.ConditionLoad
open ReleaseMachine OperandFrame

theorem sourceFuel (bs cs : Nat) (short : 8≤bs) (f : Frame (StoreFrame.size bs cs)) (st : State)
    (ord : Option Nat) (ok : WalkArithmetic.Ready bs cs f st ord) (sel : UInt8)
    (v : Bytes) (t : State) (ran : ReleaseMachine.source ord sel st=some (v,t)) :
    ∃ fee,t=WalkMeter.paid st fee 0 := by
  let p := (ArithmeticCall.args bs cs short).left
  have reader := StoreHolds.reader (StoreFrame.store bs cs) ok.store short (StoreFrame.instructionByte bs cs 1)
    (StoreFrame.ordinalPresent bs cs) (StoreFrame.ordinal bs cs) ord ok.ordinal
  rw [←selector_eq p f st ord reader sel,Option.bind_eq_some_iff] at ran
  obtain ⟨q,_,step⟩ := ran
  unfold charged at step
  by_cases funded : q.2.toNat≤st.remaining
  ·
    simp [debit,funded] at step
    exact ⟨q.2.toNat,by rw [←step.2]; rfl⟩
  · simp [debit,funded] at step

end RegScript.NanoBase.ConditionLoad
