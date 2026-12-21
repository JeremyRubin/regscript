import RegScript.Nano.Walk.MeterEvaluation

namespace RegScript.NanoBase.WalkMeter
open RegScript.ReleaseMachine ExecMeter

def paid (s : State) (fuel dispatched : Nat) : State :=
  {s with remaining:=s.remaining-fuel,dispatched:=s.dispatched+dispatched}

def chargeState (s : State) (fuel dispatched : Nat) : Option State :=
  if fuel≤s.remaining then some (paid s fuel dispatched) else none

theorem chargeState_eq (s : State) (fuel dispatched : Nat) (f32 : fuel<2^32) (s32 : s.remaining<2^32) :
    applyDelta (ofState s) ⟨fuel.toUInt32,dispatched.toUInt32,0,0⟩=(chargeState s fuel dispatched).map ofState := by
  have nat32 (v : Nat) (bound : v<2^32) : v.toUInt32.toNat=v := by
    change v%2^32=v;exact Nat.mod_eq_of_lt bound
  have compare : fuel.toUInt32≤s.remaining.toUInt32 ↔ fuel≤s.remaining := by
    rw [UInt32.le_iff_toNat_le,nat32 _ f32,nat32 _ s32]
  by_cases funded : fuel≤s.remaining
  · have sub : s.remaining.toUInt32-fuel.toUInt32=(s.remaining-fuel).toUInt32 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub_of_le _ _ (compare.mpr funded),nat32 _ f32,nat32 _ s32,nat32 _ (by omega)]
    simp [chargeState,paid,applyDelta,ofState,funded,compare,sub]
  · simp [chargeState,applyDelta,ofState,funded,compare]

theorem dispatch_eq (host : Host) (s : State) :
    (((ReleaseInterpreter.effects host).debit 1 s).map (ReleaseInterpreter.effects host).dispatch)=chargeState s 1 1 := by
  unfold chargeState
  by_cases h : 1≤s.remaining
  · rw [if_pos h]
    change ((ReleaseMachine.debit 1 s).map Prod.snd).map _=_
    simp [ReleaseMachine.debit,h,ReleaseInterpreter.effects,paid]
  · rw [if_neg h];change ((ReleaseMachine.debit 1 s).map Prod.snd).map _=_
    simp [ReleaseMachine.debit,h]

theorem repeat_eq (host : Host) (s : State) (amount : Nat) :
    (ReleaseInterpreter.effects host).debit amount s=chargeState s amount 0 := by
  change (ReleaseMachine.debit amount s).map Prod.snd=_
  by_cases h : amount≤s.remaining <;> simp [ReleaseMachine.debit,chargeState,paid,h]

end RegScript.NanoBase.WalkMeter
