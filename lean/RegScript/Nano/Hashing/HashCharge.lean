import RegScript.Nano.Mounted.Values
import RegScript.Nano.Mounted.Meter

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open ExecMeter ControlBranch PresentedExecution MeterViews OperandFrame

private abbrev cs := RawSpend.cells

def hashCharge (s : PresentedFrame.Shape) (extra fuel calls blocks : Nat) :=
  PresentedWalk.chargePlan s 64 cs (workspace extra) ⟨fuel.toUInt32,0,calls.toUInt32,blocks.toUInt32⟩

def hashPaid (st : ReleaseMachine.State) (fuel calls blocks : Nat) : ReleaseMachine.State :=
  {st with remaining:=st.remaining-fuel, hashCalls:=st.hashCalls+calls, hashBlocks:=st.hashBlocks+blocks}

/-- The hash work charge updates the actual four-lane ledger exactly
once and retains every pin outside the meter and its counters. -/
theorem hashCharge_eq (i : Input s extra) (safe : BorrowedSafe i) (refs os) (f : Frame (M s extra))
    (st : ReleaseMachine.State) (h : holds i refs os f st) (fuel calls blocks : Nat) (bound : fuel<2^32) :
    Option.Rel (fun g t => holds i refs os g t ∧ Stable s 64 cs (workspace extra) f g)
      (eval (hashCharge s extra fuel calls blocks) f) (if fuel≤st.remaining then some (hashPaid st fuel calls blocks) else none) := by
  let w := workspace extra
  let lanes := PresentedWalk.counters s 64 cs w
  let work := PresentedWalk.meter s 64 cs w
  let delta : Counters := ⟨fuel.toUInt32,0,calls.toUInt32,blocks.toUInt32⟩
  have apart : before work lanes := outside_embedding _ _ _ (PresentedWalk.meter_store s 64 cs w)
  have disjoint := before_symm _ _ apart
  let plan := hashCharge s extra fuel calls blocks
  have physical : eval plan f=run (WalkMeter.body lanes work delta) f := (correct plan f).symm
  have receipt := WalkMeter.body_eq lanes work (ofState st) delta f disjoint apart h.1.counters
  have model := ExecMeter.state_step st fuel 0 calls blocks h.1.room bound
  rw [ExecMeter.evaluate_eq] at model
  change (run (WalkMeter.body lanes work delta) f).map lanes.get=(applyDelta (ofState st) delta).map _ at receipt
  change applyDelta (ofState st) delta=_ at model
  rw [model,ReleaseMachine.debit] at receipt
  by_cases funds : fuel≤st.remaining
  · simp only [funds,if_pos,Option.map_some,Nat.add_zero] at receipt
    rw [if_pos funds,physical]
    cases ran : run (WalkMeter.body lanes work delta) f with
    | none => rw [ran] at receipt;contradiction
    | some g =>
      rw [ran,Option.map_some,Option.some.injEq] at receipt
      have fixed : Stable s 64 cs w f g := WalkMeter.outside lanes work delta f g disjoint apart ran
      have read := MeterViews.values fixed st h.1.values
      let t := hashPaid st fuel calls blocks
      have rep := ArithmeticCall.preservedStore read t rfl rfl
      have ext := congrArg (fun v => (Product.right _ extra).get v) (MeterViews.external fixed)
      apply Option.Rel.some
      refine ⟨stateEffect s extra i refs os f g st t h (h.1.ages.keep (keptAges fixed)) rfl rep h.1.fits receipt ?_ rfl (MeterViews.scanned fixed)
        (ext ▸ h.1.context) (fun j n b => MeterViews.field fixed j n b)
        (fun slot used => MeterViews.view fixed slot (safe slot used).1 (safe slot used).2),fixed⟩
      exact Nat.lt_of_le_of_lt (Nat.sub_le ..) h.1.room
  · simp only [if_neg funds,Option.map_none] at receipt
    rw [if_neg funds,physical]
    cases ran : run (WalkMeter.body lanes work delta) f with
    | none => exact .none
    | some g => rw [ran] at receipt;contradiction

end RegScript.NanoBase.MountedTrace
