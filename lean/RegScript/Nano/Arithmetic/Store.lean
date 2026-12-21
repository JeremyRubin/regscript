import RegScript.Nano.Circuit.MachineWrite
import RegScript.Nano.Storage.WriteBounds
import RegScript.Nano.Arithmetic.Call

namespace RegScript.NanoBase.ArithmeticCall
open OperandFrame ArithmeticFrame CandidateProbe ReleaseMachine

attribute [local irreducible] OperandFrame.write snapshot
set_option maxRecDepth 8192

private theorem storeOutside (bs cs : Nat) :
    before (low : Layout Width (FrameSize bs cs)) state ∧ before (high : Layout Width (FrameSize bs cs)) state := by
  constructor <;> intro i <;> simp [state,low,high,Layout.slice,ArithmeticFrame.Args] <;> omega

private theorem valuesLive (f : Frame (Size n nx ny)) (ok : ValueALU.livePacket (bits (packet.get f))) (valid_ : f valid=true) :
    low.get f live=true ∧ (f wide=true → high.get f live=true) := by
  have check (j : Fin PacketWidth) := bits_at (packet.get f) j
  obtain ⟨l,h⟩ := ok ((check ⟨1+(Width+Width),by decide⟩).trans valid_)
  refine ⟨(check 0).symm.trans l,?_⟩
  intro w
  exact (check ⟨Width,by decide⟩).symm.trans (h ((check ⟨Width+Width,by decide⟩).trans w))

private theorem resultFits (w : WriteInputs m cs) (dst : Nat) (f g : Frame m) (st : State)
    (old : StoreFrame.fits bs cs st) (apart : WriteApart w) (rep : WriteHolds w f st)
    (address : number f w.dst=dst) (done_ : run (OperandFrame.write w) f=some g) : StoreFrame.fits bs cs (snapshot w g st) := by
  have step := write_release w f st dst apart rep address
  rw [done_,Option.map_some] at step
  exact StoreFrame.after_write_fits bs cs dst st _ _ old step.symm

private theorem schedule {α : Type} (valid wide : Bool) (upper : Option α) (low : α→Option α) (f g : α) (P : Prop)
    (done_ : (if valid then (if wide then upper else some f).bind low else none)=some g)
    (single : valid=true → low f=some g → P)
    (pair_ : valid=true → wide=true → ∀ t,upper=some t → low t=some g → P) : P := by
  cases valid with
  | false => contradiction
  | true =>
    cases wide with
    | false => exact single rfl done_
    | true =>
      obtain ⟨mid,hi,lo⟩ := Option.bind_eq_some_iff.mp done_
      exact pair_ rfl rfl mid hi lo

/-- A successful arithmetic publication reconstructs every register,
bank and occupied age even when both MUL writes target bank zero. -/
theorem publish_store (bs cs : Nat) (stack : 0<bs) (f g : Frame (FrameSize bs cs)) (st : State)
    (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st) (fit : StoreFrame.fits bs cs st)
    (packet_ : ValueALU.livePacket (bits (packet.get f)))
    (done_ : run (publish (machine bs cs) stack (atByte bs cs 3) (atByte bs cs 4)) f=some g) :
    let next := snapshot ((machine bs cs).writer stack low (atByte bs cs 3)) g st
    StoreHolds (StoreFrame.store bs cs) (state.get g) next ∧ StoreFrame.fits bs cs next := by
  dsimp only
  let lo := (machine bs cs).writer stack low (atByte bs cs 3)
  let hi := (machine bs cs).writer stack high (atByte bs cs 4)
  have last_ (p : Frame (FrameSize bs cs)) (t : State) (r : StoreHolds (StoreFrame.store bs cs) (state.get p) t)
      (b : StoreFrame.fits bs cs t) (live_ : low.get p live=true) (finished : run (OperandFrame.write lo) p=some g) :
      StoreHolds (StoreFrame.store bs cs) (state.get g) (snapshot lo g t) ∧ StoreFrame.fits bs cs (snapshot lo g t) :=
    ⟨StoreFrame.after_write bs cs stack state low _ p g t r (storeOutside bs cs).1 live_ finished,
     resultFits lo _ p g t b (lower_apart bs cs stack) ((r.embed state p).writer _ stack _ _) rfl finished⟩
  apply schedule (f valid) (f wide) (run (OperandFrame.write hi) f) (run (OperandFrame.write lo)) f g _
    ((publish_steps _ _ _ _ f).symm.trans done_)
  · intro accepted lower;exact last_ f st rep fit (valuesLive f packet_ accepted).1 lower
  · intro accepted mul mid upper lower
    have live := valuesLive f packet_ accepted
    let t := snapshot hi mid st
    have r : StoreHolds (StoreFrame.store bs cs) (state.get mid) t :=
      StoreFrame.after_write bs cs stack state high _ f mid st rep (storeOutside bs cs).2 (live.2 mul) upper
    have bound := resultFits hi _ f mid st fit (upper_apart bs cs stack) ((rep.embed state f).writer _ stack _ _) rfl upper
    have lowLive : low.get mid OperandFrame.live=true :=
      (unchanged_pin hi (upper_apart bs cs stack) f mid upper _ (StoreFrame.stable_outside _ state stack high _ _ ((storeOutside bs cs).1 _))).trans live.1
    have last := last_ mid t r bound lowLive lower
    exact (snapshot_next hi lo mid g st) ▸ last

end RegScript.NanoBase.ArithmeticCall
