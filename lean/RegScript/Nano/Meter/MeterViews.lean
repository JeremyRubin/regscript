import RegScript.Nano.Storage.CursorStore
import RegScript.Nano.Meter.MeterCharge

namespace RegScript.NanoBase.MeterViews
open OperandFrame PresentedWalk CursorState TapeRefinement ControlBranch ExecMeter

set_option maxRecDepth 8192

def Stable (s : PresentedFrame.Shape) (bs cs w : Nat) (f g : Frame (size s bs cs w)) :=
  ∀ j,(counters s bs cs w).localPin j=none → (meter s bs cs w).localPin j=none → g j=f j

theorem stable (s : PresentedFrame.Shape) (bs cs w fuel dispatch : Nat) (f g : Frame (size s bs cs w))
    (ran : eval (costPlan s bs cs w fuel dispatch) f=some g) : Stable s bs cs w f g := by
  let lanes := counters s bs cs w
  let scratch := meter s bs cs w
  have off : before scratch lanes := outside_embedding (store s bs cs w) (StoreFrame.counters bs cs) scratch (meter_store s bs cs w)
  rw [←ControlBranch.correct] at ran
  exact WalkMeter.outside lanes scratch _ f g (before_symm _ _ off) off ran

theorem report (s : PresentedFrame.Shape) (bs cs w : Nat) (fuel dispatch : Nat) (f : Frame (size s bs cs w))
    (st : ReleaseMachine.State) (raw : (counters s bs cs w).get f=fun i => (encode (ofState st)).getLsbD i.val)
    (single : fuel<2^32) (room : st.remaining<2^32) :
    (eval (costPlan s bs cs w fuel dispatch) f).map (counters s bs cs w).get =
      (WalkMeter.chargeState st fuel dispatch).map (fun t i => (encode (ofState t)).getLsbD i.val) := by
  let lanes := counters s bs cs w
  let scratch := meter s bs cs w
  have off : before scratch lanes := outside_embedding (store s bs cs w) (StoreFrame.counters bs cs) scratch (meter_store s bs cs w)
  rw [←ControlBranch.correct]
  change (run (WalkMeter.body lanes scratch _) f).map lanes.get=_
  rw [WalkMeter.body_eq lanes scratch (ofState st) _ f (before_symm scratch lanes off) off raw,WalkMeter.chargeState_eq st fuel dispatch single room,Option.map_map]
  rfl

theorem view (ok : Stable s bs cs w f g) (l : Layout k (size s bs cs w))
    (ledger : before l (counters s bs cs w)) (work : before l (meter s bs cs w)) : l.get g=l.get f :=
  funext fun i => ok (l.pin i) (ledger i) (work i)

theorem scanned (ok : Stable s bs cs w f g) :
    (PresentedWalk.scanned s bs cs w).get g=(PresentedWalk.scanned s bs cs w).get f :=
  view ok _ (outside_embedding _ _ _ (scanned_store s bs cs w)) (scanned_meter s bs cs w)

theorem external (ok : Stable s bs cs w f g) : (extension s bs cs w).get g=(extension s bs cs w).get f :=
  view ok _ (outside_embedding _ _ _ (extension_store s bs cs w)) (extension_meter s bs cs w)

theorem field (ok : Stable s bs cs w f g) (offset len : Nat) (bound : offset+len≤162+8*RoutineDepth.repeatLimit) :
    (controlField s bs cs w offset len bound).get g=(controlField s bs cs w offset len bound).get f :=
  view ok _ (outside_embedding _ _ _ (controlField_store s bs cs w offset len bound)) (controlField_meter s bs cs w offset len bound)

theorem storeBit (ok : Stable s bs cs w f g) (k : Fin (StoreFrame.size bs cs))
    (off : (StoreFrame.counters bs cs).localPin k=none) : (store s bs cs w).get g k=(store s bs cs w).get f k := by
  let st := store s bs cs w
  exact ok (st.pin k) (by change (st.inside _).localPin (st.pin k)=none;simp [Layout.inside,st.read_pin,off])
    (before_symm _ _ (meter_store s bs cs w) k)

theorem values (ok : Stable s bs cs w f g) (st : ReleaseMachine.State)
    (rep : StoreHolds (StoreFrame.store bs cs) ((store s bs cs w).get f) st) :
    StoreHolds (StoreFrame.store bs cs) ((store s bs cs w).get g) st := by
  apply StoreFrame.after_counters _ _ _ _ _ rep
  intro k outside
  apply storeBit ok
  cases c : (StoreFrame.counters bs cs).localPin k with
  | none => rfl
  | some i =>
    have at_ := (StoreFrame.counters bs cs).pin_read k i c
    rw [←StoreFrame.counterResult_pin] at at_
    rw [←at_,(StoreFrame.counterResult bs cs).read_pin] at outside;contradiction

theorem positioned {origin pc len : Nat} (ok : Stable s bs cs w f g) (h : Positioned (pins s bs cs w) origin pc len os f) :
    Positioned (pins s bs cs w) origin pc len os g := by
  let p := pins s bs cs w
  have ordinal : p.ordinal.get g=p.ordinal.get f := funext fun k => storeBit ok ((StoreFrame.ordinalLayout bs cs).pin k)
    (before_symm _ _ (StoreFrame.counters_ordinal bs cs) k)
  have flag : g p.ordinalPresent=f p.ordinalPresent := by
    apply storeBit ok (StoreFrame.ordinalPresent bs cs)
    cases c : (StoreFrame.counters bs cs).localPin (StoreFrame.ordinalPresent bs cs) with
    | none => rfl
    | some i => exact False.elim (StoreFrame.counters_flag bs cs i ((StoreFrame.counters bs cs).pin_read _ _ c))
  exact ⟨(field ok 64 32 (by decide)).trans h.base,(field ok 0 32 (by decide)).trans h.cursor,
    (field ok 32 32 (by decide)).trans h.endPos,by change (if g p.ordinalPresent then some (CandidateProbe.bits (p.ordinal.get g)).toNat else none)=_;rw [ordinal,flag];exact h.ordinal⟩

end RegScript.NanoBase.MeterViews
