import RegScript.Nano.Circuit.MachineWrite
import RegScript.Nano.Ordinary.Commit

namespace RegScript.NanoBase.OrdinaryFrame
open OperandFrame CandidateProbe ReleaseMachine

private theorem registers (store : Layout (StoreFrame.size bs cs) m) (v : Frame 128) (f : Frame m) (st : State)
    (rep : StoreHolds (StoreFrame.store bs cs) (store.get f) st) :
    StoreHolds (StoreFrame.store bs cs) (store.get ((embedding store (StoreFrame.counters bs cs)).put f v)) st := by
  change StoreHolds _ (store.get ((store.inside (StoreFrame.counters bs cs)).put f v)) st
  rw [Layout.inside_put,Layout.get_put]
  apply StoreFrame.after_counters bs cs _ _ st rep
  intro j off
  cases h : (StoreFrame.counters bs cs).localPin j with
  | none => rw [Layout.put,h]
  | some i =>
    have at_ := (StoreFrame.counters bs cs).pin_read _ i h
    rw [←at_,←StoreFrame.counterResult_pin,(StoreFrame.counterResult bs cs).read_pin] at off
    contradiction

/-- Publication preserves every bank, including the older ages and the
unselected banks, through the physical counter writeback. -/
theorem committed_store (op : OrdinaryRow.Op) (bs cs : Nat) (stack : 0<bs) (store : Layout (StoreFrame.size bs cs) m)
    (temp : Layout (width op) m) (off : before store temp) (f g : Frame m) (u : Frame (width op)) (st : State)
    (rep : StoreHolds (StoreFrame.store bs cs) (store.get f) st)
    (live_ : OrdinaryRow.writes op=true → (row op).get u live=true)
    (done_ : commit op bs cs stack store temp f u=some g) :
    StoreHolds (StoreFrame.store bs cs) (store.get g) (observation op bs cs stack store temp st g).2 := by
  let w := writer op bs cs stack store temp
  let q := embedding store (StoreFrame.counters bs cs)
  let base := temp.put f u
  have same : store.get base=store.get f := by funext j;simp [base,Layout.get,Layout.put,off j]
  have holdsBase : StoreHolds (StoreFrame.store bs cs) (store.get base) st := same ▸ rep
  have outside : before w.value store := fun i => (before_symm _ _ off) ((row op).pin i)
  have apart : WriteApart w := StoreFrame.writer_apart bs cs stack store _ outside _
  have clean (i : Fin 128) : stable w (q.pin i) := by
    change stable w (store.pin ((StoreFrame.counters bs cs).pin i))
    rw [←StoreFrame.counterResult_pin]
    exact StoreFrame.stable_pin store stack _ _ _ (StoreFrame.counter_free ⟨0,stack⟩ cs _)
  let send := (if OrdinaryRow.writes op then evalWrite w else some) base
  change send.map (fun z => q.put z ((embedding temp (next op)).get z))=some g at done_
  cases sent : send with
  | none => rw [sent] at done_;contradiction
  | some z =>
    rw [sent,Option.map_some,Option.some.injEq] at done_
    subst g
    let v := (embedding temp (next op)).get z
    let t := MeteredCall.recover false st (ExecMeter.unpack (bits v))
    have ready : StoreHolds (StoreFrame.store bs cs) (store.get base) t :=
      ArithmeticCall.preservedStore holdsBase t rfl rfl
    change StoreHolds _ (store.get (q.put z v)) (snapshot w (q.put z v) (MeteredCall.recover false st (ExecMeter.unpack (bits (q.get (q.put z v))))))
    rw [Layout.get_put,snapshotMeter w q _ z v clean]
    apply registers store v z
    change StoreHolds _ (store.get z) (snapshot w z t)
    by_cases writes : OrdinaryRow.writes op=true
    · have step : evalWrite w base=some z := by simpa [send,writes] using sent
      rw [←evalWrite_eq w base apart.valueReg apart.slots] at step
      apply StoreFrame.after_write bs cs stack store w.value w.dst base z t ready outside _ step
      change ((embedding temp (row op)).get (temp.put f u)) live=true
      rw [embedding_get,Layout.get_put]; exact live_ writes
    · have eq : base=z := by simpa [send,writes] using sent
      subst z
      rw [snapshotSame w base t ((ready.embed store base).writer _ stack _ _)]
      exact ready

end RegScript.NanoBase.OrdinaryFrame
