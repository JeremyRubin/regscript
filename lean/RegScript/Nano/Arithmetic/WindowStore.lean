import RegScript.Nano.Arithmetic.Store
import RegScript.Nano.Meter.MeteredCall

namespace RegScript.NanoBase.MeteredCall
open ArithmeticCall OperandFrame MeteredArithmetic CandidateProbe ReleaseMachine

/-- Both physical publications share one store. The intermediate meter
write preserves the captured operands and both output rows. -/
theorem window_store (bs cs : Nat) (short : 8≤bs) (enter : Bool) (st : State) (f g : Frame (Size bs cs enter))
    (rep : StoreHolds (StoreFrame.store bs cs) (ArithmeticFrame.state.get (caller.get f)) st) (fit : StoreFrame.fits bs cs st)
    (ran : run (window bs cs short enter) f=some g) :
    let t := (observe enter bs cs (by omega) st g).2
    StoreHolds (StoreFrame.store bs cs) (ArithmeticFrame.state.get (caller.get g)) t ∧ StoreFrame.fits bs cs t := by
  let p := args bs cs short
  dsimp only
  rw [window,run_eq] at ran
  simp only [bind,Option.bind_eq_some_iff] at ran
  obtain ⟨computed,alu,charged,paid,final,published,last⟩ := ran
  change some (caller.put charged final)=some g at last
  cases Option.some.inj last
  let t := recover enter st (readCounters bs cs (caller.put charged final))
  have captured := captures bs cs short (caller.get f)
  rw [alu,Option.map_some] at captured
  have original : ArithmeticFrame.state.get computed=ArithmeticFrame.state.get (caller.get f) := retained _ _ _ captured
  obtain ⟨unchanged,samePacket⟩ := relocated bs cs (caller.put f computed) charged paid
  simp only [Layout.get_put] at unchanged samePacket
  have start : StoreHolds (StoreFrame.store bs cs) (ArithmeticFrame.state.get computed) t :=
    original ▸ preservedStore rep t rfl rfl
  have now := StoreFrame.after_counters bs cs _ _ t start unchanged
  have value := ArithmeticFrame.body_live _ _ _ alu
  rw [←samePacket] at value
  have ready := publish_store bs cs (by omega) (caller.get charged) final t now fit value published
  change StoreHolds _ (ArithmeticFrame.state.get (caller.get (caller.put charged final))) (snapshot _ (caller.get (caller.put charged final)) t) ∧
    StoreFrame.fits bs cs (snapshot _ (caller.get (caller.put charged final)) t)
  simp only [Layout.get_put]
  exact ready

end RegScript.NanoBase.MeteredCall
