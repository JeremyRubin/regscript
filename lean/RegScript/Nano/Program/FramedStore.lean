import RegScript.Nano.Storage.CommittedStore
import RegScript.Nano.Program.FramedValues
import RegScript.Nano.Storage.WriteBounds

namespace RegScript.NanoBase.OrdinaryFrame
open OperandFrame CandidateProbe ReleaseMachine

private theorem commit_fits (op : OrdinaryRow.Op) (bs cs : Nat) (stack : 0<bs) (store : Layout (StoreFrame.size bs cs) m)
    (temp : Layout (width op) m) (off : before store temp) (f g : Frame m) (u : Frame (width op)) (st : State)
    (rep : StoreHolds (StoreFrame.store bs cs) (store.get f) st) (bounded : StoreFrame.fits bs cs st)
    (done_ : commit op bs cs stack store temp f u=some g) :
    StoreFrame.fits bs cs (observation op bs cs stack store temp st g).2 := by
  let t := MeteredCall.recover false st (ExecMeter.unpack (bits ((next op).get u)))
  let dst := number (store.get f) (StoreFrame.instructionByte bs cs 3)
  have receipt := committed op bs cs stack store temp off f u st t dst rfl (ArithmeticCall.preservedStore rep t rfl rfl) rfl
  rw [done_,Option.map_some] at receipt
  by_cases yes : OrdinaryRow.writes op=true
  · rw [if_pos yes] at receipt
    apply StoreFrame.after_write_fits bs cs dst t _ _ bounded receipt.symm
  · rw [if_neg yes,Option.some.injEq] at receipt
    rw [congrArg Prod.snd receipt];exact bounded

theorem body_store (op : OrdinaryRow.Op) (bs cs : Nat) (short : 8≤bs) (store : Layout (StoreFrame.size bs cs) m)
    (temp : Layout (width op) m) (off : before store temp) (f g : Frame m) (st : State)
    (rep : StoreHolds (StoreFrame.store bs cs) (store.get f) st) (bounded : StoreFrame.fits bs cs st) (ran : run (body op bs cs short store temp) f=some g) :
    StoreHolds (StoreFrame.store bs cs) (store.get g) (observation op bs cs (by omega) store temp st g).2 ∧
    StoreFrame.fits bs cs (observation op bs cs (by omega) store temp st g).2 := by
  rw [fired op bs cs short store temp f off] at ran
  obtain ⟨pair,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨u,calc_,done_⟩ := Option.bind_eq_some_iff.mp ran
  exact ⟨committed_store op bs cs _ store temp off f g u st rep (fun w => calculate_present op _ u w calc_) done_,
    commit_fits op bs cs _ store temp off f g u st rep bounded done_⟩

end RegScript.NanoBase.OrdinaryFrame

namespace RegScript.NanoBase.WalkOrdinary
open OperandFrame CandidateProbe WalkArithmetic ReleaseMachine

theorem mounted_store (p : Ports n m bs cs) (short : 8≤bs) (away : before p.source p.store) (free : before p.store p.temp)
    (op : OrdinaryRow.Op) (h : UInt8) (pc len : Nat) (f g : Frame m) (st : State) (ord : Option Nat)
    (start : Ready bs cs (p.store.get f) st ord) (bounded : StoreFrame.fits bs cs st)
    (ran : ControlBranch.eval (plan p short free op h pc len) f=some g) :
    StoreHolds (StoreFrame.store bs cs) (p.store.get g)
      (OrdinaryFrame.observation op bs cs (by omega) p.store (selected op p.temp) st g).2 ∧
    StoreFrame.fits bs cs (OrdinaryFrame.observation op bs cs (by omega) p.store (selected op p.temp) st g).2 := by
  have low := (ControlBranch.correct (plan p short free op h pc len) f).symm.trans
    (congrArg (fun b => run b f) (plan_eq p short free op h pc len))
  rw [low,body_eq] at ran
  by_cases yes : len=if OrdinaryRow.binary op then 4 else 3
  · rw [if_pos yes,prepare_eq p away,Option.bind_some] at ran
    apply OrdinaryFrame.body_store op bs cs short _ _ _ _ _ st (prepared_eq p op h pc f st ord start).1.store bounded ran
    intro i;simp [selected,Layout.inside,free i]
  · rw [if_neg yes] at ran; contradiction

end RegScript.NanoBase.WalkOrdinary


namespace RegScript.NanoBase.PresentedWalk
open OperandFrame WalkArithmetic WalkOrdinary ReleaseMachine

/-- Relate successes as well as rejections at the source-C framed
entry. Every represented register and bank remains available to the
next operation under the same payload and allocation bounds. -/
theorem sourceValues_store (s : PresentedFrame.Shape) (bs cs extra : Nat) (short : 8≤bs)
    (ops : TapeWalk.Handlers (size s bs cs extra)) (op : OrdinaryRow.Op) (h : UInt8) (pc len : Nat)
    (f : Frame (size s bs cs extra)) (host : Host) (st : State) (ords : List Nat)
    (header : h.toNat/16=11) (width : len=if OrdinaryRow.binary op then 4 else 3)
    (ready : Ready bs cs ((store s bs cs extra).get f) st ords.head?) (fit : StoreFrame.fits bs cs st)
    (bound : st.remaining<2^32)
    (scalar : op=.size → CandidateProbe.octet ((scanned s bs cs extra).get f) (wire s (pc+2)) ≠ 15) :
    Option.Rel (fun g t => StoreHolds (StoreFrame.store bs cs) ((store s bs cs extra).get g) t ∧ StoreFrame.fits bs cs t)
      (ControlBranch.eval ((arms s bs cs extra short ops).policy h (OrdinaryRow.opcode op) pc len) f)
      (sourceOrdinary host ords pc h (OrdinaryRow.opcode op::operandBytes (ordinaryPorts s bs cs extra) op pc f []) st) := by
  rw [←sourceValues s bs cs extra short ops op h pc len f host st ords header width ready fit bound scalar,
    ordinaryRoute s bs cs extra short ops op h pc len f scalar]
  let cleared := {st with code:=[]}
  have begin_ : Ready bs cs ((store s bs cs extra).get f) cleared ords.head? :=
    ⟨ArithmeticCall.preservedStore ready.store cleared rfl rfl,ready.counters,ready.ordinal⟩
  cases ran : ControlBranch.eval (plan (ordinaryPorts s bs cs extra) short (store_work s bs cs extra) op h pc len) f with
  | none => exact .none
  | some g =>
    exact .some (mounted_store (ordinaryPorts s bs cs extra) short (scanned_store s bs cs extra) (store_work s bs cs extra)
      op h pc len f g cleared ords.head? begin_ fit ran)

end RegScript.NanoBase.PresentedWalk
