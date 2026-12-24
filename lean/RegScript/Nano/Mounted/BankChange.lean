import RegScript.Nano.Mounted.Values

namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution

private abbrev cs := RawSpend.cells

theorem thenMap {x : Option α} {y : Option β} (rel : Option.Rel r x y) (left : α → Option γ) (right : β → δ)
    (kept : ∀ a b,y=some b → r a b → Option.Rel q (left a) (some (right b))) :
    Option.Rel q (x.bind left) (y.map right) := by
  cases rel with
  | none => exact .none
  | some h => exact kept _ _ rfl h

theorem costBody (s : PresentedFrame.Shape) (bs cs w fuel : Nat) (f : Frame (PresentedWalk.size s bs cs w)) :
    run (PresentedWalk.cost s bs cs w fuel 0) f=ControlBranch.eval (PresentedWalk.costPlan s bs cs w fuel 0) f :=
  ControlBranch.correct (PresentedWalk.costPlan s bs cs w fuel 0) f

private theorem otherwise (state : Layout (StoreFrame.size bs cs) m) (id : Fin bs) (j : Fin m)
    (off : state.localPin j=none) : StoreFrame.unrelated ((StoreFrame.store bs cs).embed state) id j := by
  refine ⟨fun _ => ?_,?_,fun _ => ?_⟩ <;> simp [MachineStore.embed,BankRegion.embed,embedding,off]

private theorem liftAway (state : Layout n m) (p : Layout k n) (j : Fin n) (off : p.localPin j=none) :
    (embedding state p).localPin (state.pin j)=none := by
  simp only [embedding,state.read_pin,Option.bind_some,off]

private theorem counter (state : Layout (StoreFrame.size bs cs) m) (id : Fin bs) (j : Fin 128) :
    StoreFrame.unrelated ((StoreFrame.store bs cs).embed state) id ((state.inside (StoreFrame.counters bs cs)).pin j) := by
  let bit : Fin 129 := ⟨j.val,by have := j.isLt;omega⟩
  have clean : StoreFrame.unrelated (StoreFrame.store bs cs) id ((StoreFrame.counters bs cs).pin j) :=
    (StoreFrame.counterResult_pin bs cs j) ▸ StoreFrame.counter_free id cs bit
  exact ⟨fun r => liftAway state _ _ (clean.1 r),liftAway state _ _ clean.2.1,fun cell => liftAway state _ _ (clean.2.2 cell)⟩

/-- Lift a register or single-bank mutation over the complete recursive
frame invariant after any associated debit has been applied. -/
theorem bankChange (i : Input s extra) (refs os) (f g : Frame (M s extra)) (st : ReleaseMachine.State)
    (registers : Fin 15 → Bytes) (banks : List ReleaseMachine.Bank) (id : Fin 64)
    (old : holds i refs os f st) (borrow : ∀ slot,i.borrowed=some slot → before slot (MountedSeed.store s extra))
    (store : StoreHolds (StoreFrame.store 64 cs) ((MountedSeed.store s extra).get g) {st with registers,banks})
    (fits : StoreFrame.fits 64 cs {st with registers,banks})
    (keep : ∀ j,StoreFrame.unrelated ((StoreFrame.store 64 cs).embed (MountedSeed.store s extra)) id j → g j=f j) :
    holds i refs os g {st with registers,banks} := by
  let w := workspace extra
  let state := MountedSeed.store s extra
  have read {n} (p : Layout n (M s extra)) (apart : before p state) : p.get g=p.get f :=
    funext fun j => keep _ (otherwise state id _ (apart j))
  have current : (PresentedWalk.counters s 64 cs w).get g=(PresentedWalk.counters s 64 cs w).get f :=
    funext fun j => keep _ (counter state id j)
  have agePins : (StoreFrame.ageFile 64 cs).get (state.get g)=(StoreFrame.ageFile 64 cs).get (state.get f) := by
    funext j
    exact keep _ ⟨fun r => liftAway state _ _ (before_symm _ _ (StoreFrame.age_register 64 cs r) j),
      liftAway state _ _ (before_symm _ _ (StoreFrame.age_count id cs) j),
      fun cell => liftAway state _ _ (before_symm _ _ (StoreFrame.age_slot id cell) j)⟩
  refine dataEffect s extra i refs os f g st _ old (old.1.ages.keep agePins) rfl store fits ?_ old.1.room rfl rfl rfl
    (read _ (PresentedWalk.scanned_store s 64 cs w)) (read _ (PresentedWalk.extension_store s 64 cs w))
    (fun j n inside => read _ (PresentedWalk.controlField_store s 64 cs w j n inside)) (fun slot h => read slot (borrow slot h))
  rw [current,old.1.counters]
  have encoded (c : ExecMeter.Counters) : bits (fun j : Fin 128 => (ExecMeter.encode c).getLsbD j.val)=ExecMeter.encode c :=
    BitVec.eq_of_getLsbD_eq fun k h => bits_at _ ⟨k,h⟩
  rw [encoded,ExecMeter.unpack_encode];rfl

end RegScript.NanoBase.MountedTrace
