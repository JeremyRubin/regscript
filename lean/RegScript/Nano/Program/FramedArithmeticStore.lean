import RegScript.Nano.Arithmetic.WindowStore
import RegScript.Nano.Program.FramedValues

namespace RegScript.NanoBase.WalkArithmetic
open OperandFrame CandidateProbe ReleaseMachine

theorem executed (src : Layout n m) (wire : UlebSelect.BytePins n) (block : Layout (MeteredCall.Size bs cs false) m)
    (short : 8≤bs) (h k : UInt8) (pc len : Nat) (f g : Frame m) (ran : run (body src wire block short h k pc len) f=some g) :
    ∃ t u,run (prepare src wire block h k pc) f=some t ∧ run (MeteredCall.window bs cs short false) (block.get t)=some u ∧ g=block.put t u := by
  let step := (prepare src wire block h k pc).seq (block.link (MeteredCall.window bs cs short false))
  have pass : run step f=some g := by
    by_cases mul : k=32
    · subst k
      simp only [body,if_true] at ran
      split at ran <;> try contradiction
      rw [upper_eq] at ran;split at ran <;> first | exact ran | contradiction
    · simp only [body,if_neg mul] at ran;split at ran <;> first | exact ran | contradiction
  change ((run (prepare src wire block h k pc) f).bind (run (block.link (MeteredCall.window bs cs short false))))=some g at pass
  obtain ⟨t,load,completed⟩ := Option.bind_eq_some_iff.mp pass
  rw [Layout.link_eq] at completed
  obtain ⟨u,accepted,same⟩ := Option.map_eq_some_iff.mp completed
  exact ⟨t,u,load,accepted,same.symm⟩

theorem complete_store (src : Layout n m) (wire : UlebSelect.BytePins n) (block : Layout (MeteredCall.Size bs cs false) m)
    (short : 8≤bs) (h k : UInt8) (pc len : Nat) (f g : Frame m) (st : State) (ord : Option Nat)
    (away : before src ((machine block).inside (StoreFrame.argumentLayout bs cs))) (old : Ready bs cs ((machine block).get f) st ord)
    (fit : StoreFrame.fits bs cs st) (ran : run (body src wire block short h k pc len) f=some g) :
    let t := (MeteredCall.observe false bs cs (by omega) st (block.get g)).2
    StoreHolds (StoreFrame.store bs cs) ((machine block).get g) t ∧ StoreFrame.fits bs cs t := by
  dsimp only
  obtain ⟨t,u,load,done_,rfl⟩ := executed src wire block short h k pc len f g ran
  have ready := (loaded src wire block h k pc f t st ord away old load).1.store
  simp only [machine,Layout.inside_get,Layout.get_put] at ready ⊢
  exact MeteredCall.window_store bs cs short false st (block.get t) u ready fit done_

end RegScript.NanoBase.WalkArithmetic

namespace RegScript.NanoBase.PresentedWalk
open OperandFrame WalkArithmetic ReleaseMachine

theorem sourceArithmetic_store (s : PresentedFrame.Shape) (bs cs extra : Nat) (short : 8≤bs)
    (ops : TapeWalk.Handlers (size s bs cs extra)) (h k : UInt8) (supported : handles k.toNat)
    (pc len : Nat) (f : Frame (size s bs cs extra)) (host : Host) (st : State) (ords : List Nat)
    (header : h.toNat/16=11) (width : len=if k=32 then 5 else 4)
    (ready : Ready bs cs ((store s bs cs extra).get f) st ords.head?) (fit : StoreFrame.fits bs cs st)
    (bound : st.remaining<2^32) :
    Option.Rel (fun g t => StoreHolds (StoreFrame.store bs cs) ((store s bs cs extra).get g) t ∧ StoreFrame.fits bs cs t)
      (ControlBranch.eval ((arms s bs cs extra short ops).policy h k pc len) f)
      (sourceOrdinary host ords pc h (k::operands (decoded (wire s) h k pc ((scanned s bs cs extra).get f)) []) st) := by
  rw [←sourceArithmetic s bs cs extra short ops h k supported pc len f host st ords header width ready bound]
  delta arms
  simp only [if_pos supported,ControlBranch.eval]
  let cleared := {st with code:=[]}
  have begin_ : Ready bs cs ((store s bs cs extra).get f) cleared ords.head? :=
    ⟨ArithmeticCall.preservedStore ready.store cleared rfl rfl,ready.counters,ready.ordinal⟩
  cases e : run (WalkArithmetic.body (scanned s bs cs extra) (wire s) (arithmetic s bs cs extra) short h k pc len) f with
  | none => exact .none
  | some g =>
    apply Option.Rel.some
    apply complete_store _ _ (arithmetic s bs cs extra) short h k pc len f g cleared ords.head? _ begin_ fit e
    intro i
    change (((store s bs cs extra).localPin ((scanned s bs cs extra).pin i)).bind _)=none
    rw [scanned_store s bs cs extra i];rfl

end RegScript.NanoBase.PresentedWalk
