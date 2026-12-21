import RegScript.Nano.Program.FramedStore

namespace RegScript.NanoBase.OrdinaryFrame
open OperandFrame CandidateProbe ReleaseMachine

/-- The meter lanes committed to the store are exactly those of the
calculated packet. An aliased destination cannot modify that packet. -/
theorem committed_counters (op : OrdinaryRow.Op) (bs cs : Nat) (stack : 0<bs) (store : Layout (StoreFrame.size bs cs) m)
    (temp : Layout (width op) m) (off : before store temp) (f g : Frame m) (u : Frame (width op))
    (done_ : commit op bs cs stack store temp f u=some g) :
    (StoreFrame.counters bs cs).get (store.get g)=(next op).get u := by
  let w := writer op bs cs stack store temp
  let base := temp.put f u
  let q := embedding store (StoreFrame.counters bs cs)
  let send := (if OrdinaryRow.writes op then evalWrite w else some) base
  change send.map (fun z => q.put z ((embedding temp (next op)).get z))=some g at done_
  obtain ⟨z,sent,rfl⟩ := Option.map_eq_some_iff.mp done_
  change q.get (q.put z _)=_
  rw [Layout.get_put,embedding_get]
  suffices keep : temp.get z=temp.get base by rw [keep];simp [base]
  by_cases writes : OrdinaryRow.writes op=true
  · have sending : ((destination w).eval base).map (written w base)=some z := by simpa only [send,if_pos writes,evalWrite] using sent
    obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp sending
    funext j;exact written_other w base d _ (StoreFrame.stable_outside _ store stack w.value w.dst _ (before_symm _ _ off j))
  · have eq : base=z := by simpa [send,writes] using sent
    rw [eq]

private theorem billed (op : OrdinaryRow.Op) (s : Frame n) (old : Frame (width op)) (x y : Transfer n) (meter : Frame 128)
    (st : State) (initial : ExecMeter.unpack (bits meter)=ExecMeter.ofState st) (bound : st.remaining<2^32)
    (hx : (rowValue s x.1).length≤520) (hy : OrdinaryRow.binary op=true → (rowValue s y.1).length≤520)
    (u : Frame (width op)) (ran : run (calculate op) (prepared op old s x y meter)=some u) :
    let c := ExecMeter.unpack (bits ((next op).get u))
    c=ExecMeter.ofState (MeteredCall.recover false st c) := by
  have got := invocation op old s x y meter st initial bound hx hy
  dsimp only at got
  rw [ran,Option.map_some] at got
  by_cases valid : OrdinaryRow.valid op (rowValue s x.1)=true
  case neg => rw [if_neg valid] at got;contradiction
  rw [if_pos valid] at got
  obtain ⟨t,payment,eq⟩ := Option.map_eq_some_iff.mp got.symm
  have c := congrArg Prod.fst eq
  change ExecMeter.ofState t=ExecMeter.unpack (bits ((next op).get u)) at c
  have paid := (OrdinaryRow.fields op st t _ _ _ _ bound payment).1
  dsimp only; rw [←c,paid]

private theorem captured_bounds (op : OrdinaryRow.Op) (p : ArithmeticFrame.Inputs n cs) (s : Frame n) (x y : Transfer n)
    (chosen : transfers op p.left p.right s=some (x,y))
    (left : ∀ q,selected p.left s=some q → (rowValue s q.1).length≤520)
    (right : ∀ q,selected p.right s=some q → (rowValue s q.1).length≤520) :
    (rowValue s x.1).length≤520 ∧ (OrdinaryRow.binary op=true → (rowValue s y.1).length≤520) := by
  by_cases binary : OrdinaryRow.binary op=true
  · simp only [transfers,bind,binary,if_true,Option.bind_eq_some_iff] at chosen
    obtain ⟨l,hl,r,hr,eq⟩ := chosen
    cases eq;exact ⟨left _ hl,fun _ => right _ hr⟩
  · simp only [transfers,bind,if_neg binary,Option.bind_eq_some_iff] at chosen
    obtain ⟨l,hl,eq⟩ := chosen
    rcases eq with ⟨r,hr,eq⟩
    cases eq;exact ⟨left _ hl,fun no => False.elim (binary no)⟩

theorem stored_counters (op : OrdinaryRow.Op) (bs cs : Nat) (short : 8≤bs) (store : Layout (StoreFrame.size bs cs) m)
    (temp : Layout (width op) m) (off : before store temp) (f g : Frame m) (st : State) (ord : Option Nat)
    (ready : WalkArithmetic.Ready bs cs (store.get f) st ord) (fit : StoreFrame.fits bs cs st)
    (bound : st.remaining<2^32) (ran : run (body op bs cs short store temp) f=some g) :
    ExecMeter.unpack (bits ((StoreFrame.counters bs cs).get (store.get g))) =
      ExecMeter.ofState (observation op bs cs (by omega) store temp st g).2 := by
  rw [fired op bs cs short store temp f off] at ran
  obtain ⟨⟨x,y⟩,got,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨u,calc_,done_⟩ := Option.bind_eq_some_iff.mp ran
  let p := ArithmeticCall.args bs cs short
  let s := store.get f
  have lengths := selected_fits bs cs short st s ord ready.store fit ready.ordinal
  have used := captured_bounds op p s x y got (lengths 1) (lengths 2)
  have c := billed op s (temp.get f) x y _ st ready.counters bound used.1 used.2 u calc_
  let v := (StoreFrame.counters bs cs).get (store.get g)
  change ExecMeter.unpack (bits v)=ExecMeter.ofState (MeteredCall.recover false st (ExecMeter.unpack (bits v)))
  dsimp only [v]
  rw [committed_counters op bs cs _ store temp off f g u done_]
  exact c

end RegScript.NanoBase.OrdinaryFrame


namespace RegScript.NanoBase.WalkOrdinary
open OperandFrame CandidateProbe WalkArithmetic ReleaseMachine

theorem mounted_counters (p : Ports n m bs cs) (short : 8≤bs) (away : before p.source p.store) (free : before p.store p.temp)
    (op : OrdinaryRow.Op) (h : UInt8) (pc len : Nat) (f g : Frame m) (st : State) (ord : Option Nat)
    (old : Ready bs cs (p.store.get f) st ord) (fits : StoreFrame.fits bs cs st) (bound : st.remaining<2^32)
    (ran : ControlBranch.eval (plan p short free op h pc len) f=some g) :
    ExecMeter.unpack (bits ((StoreFrame.counters bs cs).get (p.store.get g))) =
      ExecMeter.ofState (OrdinaryFrame.observation op bs cs (by omega) p.store (selected op p.temp) st g).2 := by
  have low := (ControlBranch.correct (plan p short free op h pc len) f).symm.trans
    (congrArg (fun b => run b f) (plan_eq p short free op h pc len))
  rw [low,body_eq] at ran
  by_cases yes : len=if OrdinaryRow.binary op then 4 else 3
  · rw [if_pos yes,prepare_eq p away,Option.bind_some] at ran
    exact OrdinaryFrame.stored_counters op bs cs short p.store _ (by intro i;simp [selected,Layout.inside,free i])
      _ g st ord (prepared_eq p op h pc f st ord old).1 fits bound ran
  · rw [if_neg yes] at ran;contradiction

end RegScript.NanoBase.WalkOrdinary
