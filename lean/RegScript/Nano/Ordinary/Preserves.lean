import RegScript.Nano.Storage.AgeWrites
import RegScript.Nano.Program.FramedStore

namespace RegScript.NanoBase.OrdinaryFrame
open OperandFrame

/-- Store publication, even with a stack destination, preserves every bit
of the separate cursor age file and every bit outside the machine. -/
def Untouched (store : Layout (StoreFrame.size bs cs) m) (j : Fin m) :=
  store.localPin j=none ∨ ∃ i, j=store.pin ((StoreFrame.ageFile bs cs).pin i)

private theorem commit_outside (op : OrdinaryRow.Op) (bs cs : Nat) (stack : 0<bs) (store : Layout (StoreFrame.size bs cs) m)
    (temp : Layout (width op) m) (f g : Frame m) (u : Frame (width op))
    (done_ : commit op bs cs stack store temp f u=some g) (j : Fin m) (a : Untouched store j) (b : temp.localPin j=none) :
    g j=f j := by
  let w := writer op bs cs stack store temp
  let base := temp.put f u
  let q := embedding store (StoreFrame.counters bs cs)
  have stable : stable w j := by
    rcases a with off | ⟨i,rfl⟩
    · exact StoreFrame.stable_outside (StoreFrame.store bs cs) store stack w.value w.dst _ off
    · exact StoreFrame.stable_pin store stack w.value w.dst _ (StoreFrame.age_unrelated ⟨0,stack⟩ cs i)
  let send := (if OrdinaryRow.writes op then evalWrite w else some) base
  change send.map (fun z => q.put z ((embedding temp (next op)).get z))=some g at done_
  obtain ⟨z,sent,eq⟩ := Option.map_eq_some_iff.mp done_
  subst g
  have qoff : q.localPin j=none := by
    rcases a with off | ⟨i,rfl⟩
    · simp [q,embedding,off]
    · simp [q,embedding,store.read_pin,before_symm _ _ (StoreFrame.age_counters bs cs) i]
  rw [Layout.put,qoff]
  have old : base j=f j := by simp [base,Layout.put,b]
  by_cases writes : OrdinaryRow.writes op=true
  · have sending : ((destination w).eval base).map (written w base)=some z := by simpa only [send,if_pos writes,evalWrite] using sent
    obtain ⟨d,_,eq⟩ := Option.map_eq_some_iff.mp sending
    subst z;exact (written_other w base d j stable).trans old
  · have eq : base=z := by simpa [send,writes] using sent
    exact eq ▸ old

theorem body_outside (op : OrdinaryRow.Op) (bs cs : Nat) (short : 8≤bs) (store : Layout (StoreFrame.size bs cs) m)
    (temp : Layout (width op) m) (off : before store temp) (f g : Frame m)
    (done_ : run (body op bs cs short store temp) f=some g) (j : Fin m)
    (a : Untouched store j) (b : temp.localPin j=none) : g j=f j := by
  rw [fired op bs cs short store temp f off] at done_
  obtain ⟨pair,_,ran⟩ := Option.bind_eq_some_iff.mp done_
  obtain ⟨u,_,committed⟩ := Option.bind_eq_some_iff.mp ran
  exact commit_outside op bs cs _ store temp f g u committed j a b

end RegScript.NanoBase.OrdinaryFrame

namespace RegScript.NanoBase.WalkOrdinary
open OperandFrame CandidateProbe

private theorem prepared_outside (p : Ports n m bs cs) (op : OrdinaryRow.Op) (h : UInt8) (pc : Nat)
    (f : Frame m) (j : Fin m) (off : OrdinaryFrame.Untouched p.store j) : prepared p op h pc f j=f j := by
  have same (i : Fin 5) (v : Frame 8) (f : Frame m) : save p i v f j=f j := by
    rcases off with clear | ⟨k,rfl⟩
    · simp [save,Layout.put,Layout.inside,clear]
    · simp [save,Layout.put,Layout.inside,p.store.read_pin,slot,StoreFrame.age_argument bs cs i k]
  unfold prepared
  rw [same];split <;> simp only [same]

theorem preserved (p : Ports n m bs cs) (short : 8≤bs) (away : before p.source p.store) (free : before p.store p.temp)
    (op : OrdinaryRow.Op) (h : UInt8) (pc len : Nat) (f g : Frame m)
    (ran : ControlBranch.eval (plan p short free op h pc len) f=some g) (j : Fin m)
    (a : OrdinaryFrame.Untouched p.store j) (b : p.temp.localPin j=none) : g j=f j := by
  have low := (ControlBranch.correct (plan p short free op h pc len) f).symm.trans
    (congrArg (fun b => run b f) (plan_eq p short free op h pc len))
  rw [low,body_eq] at ran
  by_cases yes : len=if OrdinaryRow.binary op then 4 else 3
  · rw [if_pos yes,prepare_eq p away,Option.bind_some] at ran
    exact (OrdinaryFrame.body_outside op bs cs short p.store _ (by intro i;simp [selected,Layout.inside,free i])
      _ g ran j a (by simp [selected,Layout.inside,b])).trans (prepared_outside p op h pc f j a)
  · rw [if_neg yes] at ran;contradiction

theorem preserved_ages (p : Ports n m bs cs) (short : 8≤bs) (away : before p.source p.store) (free : before p.store p.temp)
    (op : OrdinaryRow.Op) (h : UInt8) (pc len : Nat) (f g : Frame m)
    (ran : ControlBranch.eval (plan p short free op h pc len) f=some g) :
    (StoreFrame.ageFile bs cs).get (p.store.get g)=(StoreFrame.ageFile bs cs).get (p.store.get f) :=
  funext fun j => preserved p short away free op h pc len f g ran _ (.inr ⟨j,rfl⟩) (free _)

end RegScript.NanoBase.WalkOrdinary
