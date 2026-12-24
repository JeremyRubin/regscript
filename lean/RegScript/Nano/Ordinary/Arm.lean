import RegScript.Nano.Control.TapeInvocation
import RegScript.Nano.Ordinary.Arguments
import RegScript.Nano.Ordinary.Instruction
import RegScript.Nano.Values.SelectedValue
import RegScript.Nano.Presented.Walk
import RegScript.ReleaseOrdinary

set_option maxRecDepth 16384
set_option maxHeartbeats 260000

namespace RegScript.NanoBase.WalkOrdinary
open OperandFrame WalkArithmetic CandidateProbe ReleaseMachine

attribute [local irreducible] OrdinaryFrame.body OrdinaryFrame.observation OrdinaryRow.release
  OrdinaryFrame.width OrdinaryFrame.writer runArm selected prepared

def operandBytes (p : Ports n m bs cs) (op : OrdinaryRow.Op) (pc : Nat) (f : Frame m) (tail : Bytes) :=
  octet (p.source.get f) (p.wire (pc+2)) :: (if OrdinaryRow.binary op then octet (p.source.get f) (p.wire (pc+3)) :: tail else tail)

private theorem computed (p : Ports n m bs cs) (short : 8≤bs) (free : before p.store p.temp)
    (op : OrdinaryRow.Op) (h : UInt8) (pc : Nat) (f : Frame m) (st : State)
    (ords : List Nat) (tail : Bytes) (ready : Ready bs cs (p.store.get f) st ords.head?) (fit : StoreFrame.fits bs cs st)
    (bound : st.remaining<2^32) (code : st.code=operandBytes p op pc f tail) :
    (run (OrdinaryFrame.body op bs cs short p.store (selected op p.temp)) (prepared p op h pc f)).map
      (OrdinaryFrame.observation op bs cs (by omega) p.store (selected op p.temp) {st with code:=tail}) = OrdinaryRow.release op ords (h.toNat%16) st := by
  obtain ⟨now,l,r,d⟩ := prepared_eq p op h pc f st ords.head? ready
  have clear : before p.store (selected op p.temp) := by intro i;simp [selected,Layout.inside,free i]
  have step := OrdinaryFrame.instruction op bs cs short p.store (selected op p.temp) clear (prepared p op h pc f) st (h.toNat%16) ords
    (octet (p.source.get f) (p.wire (pc+2))) (octet (p.source.get f) (p.wire (pc+3))) tail now.store now.counters
    now.ordinal d l r bound code (selected_fits bs cs short st (p.store.get (prepared p op h pc f)) ords.head? now.store fit now.ordinal)
  exact step

private theorem choose {α β : Type} (yes : Prop) [Decidable yes] (before_ : Option α) (after_ : α→Option α)
    (read : α→β) (a : α) (answer : Option β) (prepared_ : before_=some a) (computed_ : (after_ a).map read=answer) :
    (if yes then before_.bind after_ else none).map read=if yes then answer else none := by
  cases ‹Decidable yes› <;> simp_all

/-- Start with live opcode bytes and an arbitrary represented store.
No selector, bank fee, result bytes or counter receipt is supplied. -/
theorem mounted (p : Ports n m bs cs) (short : 8≤bs) (away : before p.source p.store) (free : before p.store p.temp)
    (op : OrdinaryRow.Op) (h : UInt8) (pc len : Nat) (f : Frame m) (host : ReleaseMachine.Host) (st : State)
    (ords : List Nat) (tail : Bytes) (ready : Ready bs cs (p.store.get f) st ords.head?) (fit : StoreFrame.fits bs cs st)
    (bound : st.remaining<2^32) (code : st.code=operandBytes p op pc f tail)
    (plain : op=.size → octet (p.source.get f) (p.wire (pc+2)) ≠ 15) :
    (ControlBranch.eval (plan p short free op h pc len) f).map
      (OrdinaryFrame.observation op bs cs (by omega) p.store (selected op p.temp) {st with code:=tail}) =
    if len=(if OrdinaryRow.binary op then 4 else 3) then
      runArm false host ords (OrdinaryRow.opcode op) (h.toNat%16) (OrdinaryRow.arm op) st else none := by
  let obs := OrdinaryFrame.observation op bs cs (by omega) p.store (selected op p.temp) {st with code:=tail}
  have lowered := (ControlBranch.correct (plan p short free op h pc len) f).symm.trans
    (congrArg (fun b => run b f) (plan_eq p short free op h pc len))
  have routed := lowered.trans (body_eq p short op h pc len f)
  have calc_ := (computed p short free op h pc f st ords tail ready fit bound code).trans
    (OrdinaryRow.release_eq op host ords (h.toNat%16) st (by
      intro size
      simp [code,operandBytes,plain size]))
  exact (congrArg (fun x : Option (Frame m) => x.map obs) routed).trans
    (choose (len=if OrdinaryRow.binary op then 4 else 3) _ _ obs _ _ (prepare_eq p away op h pc f) calc_)

end RegScript.NanoBase.WalkOrdinary

namespace RegScript.NanoBase.PresentedWalk
open OperandFrame CandidateProbe ReleaseMachine WalkOrdinary

def ordinaryPorts (s : PresentedFrame.Shape) (bs cs extra : Nat) : Ports (PresentedScan.size s) (size s bs cs extra) bs cs :=
  ⟨scanned s bs cs extra,wire s,store s bs cs extra,rowWork s bs cs extra⟩

theorem ordinaryRoute (s : PresentedFrame.Shape) (bs cs extra : Nat) (short : 8≤bs)
    (ops : TapeWalk.Handlers (size s bs cs extra)) (op : OrdinaryRow.Op) (h : UInt8) (pc len : Nat)
    (f : Frame (size s bs cs extra))
    (plain : op=.size → octet ((scanned s bs cs extra).get f) (wire s (pc+2)) ≠ 15) :
    ControlBranch.eval ((arms s bs cs extra short ops).policy h (OrdinaryRow.opcode op) pc len) f =
      ControlBranch.eval (WalkOrdinary.plan (ordinaryPorts s bs cs extra) short (store_work s bs cs extra) op h pc len) f := by
  have onlyRow (x : OrdinaryRow.Op) : ¬WalkArithmetic.handles (OrdinaryRow.opcode x).toNat ∧
      ¬(44≤(OrdinaryRow.opcode x).toNat ∧ (OrdinaryRow.opcode x).toNat≤46) := by
    cases x with
    | bytes k => cases k <;> decide
    | logic k => cases k <;> decide
    | _ => decide
  delta arms
  simp only [if_neg (onlyRow op).1,if_neg (onlyRow op).2,OrdinaryRow.decoded]
  by_cases size : (OrdinaryRow.opcode op).toNat=11
  · have opSize : op=.size := by
      cases op with
      | bytes k => cases k <;> contradiction
      | logic k => cases k <;> contradiction
      | size => rfl
      | _ => contradiction
    let sel := octet ((scanned s bs cs extra).get f) (wire s (pc+2))
    rw [if_pos size]
    erw [TapeInvocation.selectWord _ 255 sel.toNat _ f (congrArg UInt8.toNat (rfl : sel=sel))
      (by have := sel.toNat_lt;omega)]
    rw [show sel.toNat.toUInt8=sel from UInt8.ofNat_toNat,if_neg (plain opSize)]
    rfl
  · rw [if_neg size]
    rfl

theorem policyOrdinary (s : PresentedFrame.Shape) (bs cs extra : Nat) (short : 8≤bs)
    (ops : TapeWalk.Handlers (size s bs cs extra)) (op : OrdinaryRow.Op) (h : UInt8) (pc len : Nat)
    (f : Frame (size s bs cs extra)) (host : ReleaseMachine.Host) (st : State) (ords : List Nat) (tail : Bytes)
    (ready : WalkArithmetic.Ready bs cs ((store s bs cs extra).get f) st ords.head?) (fit : StoreFrame.fits bs cs st)
    (bound : st.remaining<2^32) (code : st.code=operandBytes (ordinaryPorts s bs cs extra) op pc f tail)
    (plain : op=.size → octet ((scanned s bs cs extra).get f) (wire s (pc+2)) ≠ 15) :
    (ControlBranch.eval ((arms s bs cs extra short ops).policy h (OrdinaryRow.opcode op) pc len) f).map
      (OrdinaryFrame.observation op bs cs (by omega) (store s bs cs extra) (WalkOrdinary.selected op (rowWork s bs cs extra))
        {st with code:=tail}) =
    if len=(if OrdinaryRow.binary op then 4 else 3) then
      runArm false host ords (OrdinaryRow.opcode op) (h.toNat%16) (OrdinaryRow.arm op) st else none := by
  rw [ordinaryRoute s bs cs extra short ops op h pc len f plain]
  exact WalkOrdinary.mounted (ordinaryPorts s bs cs extra) short (scanned_store s bs cs extra) (store_work s bs cs extra) op h pc len f host
    st ords tail ready fit bound code plain

end RegScript.NanoBase.PresentedWalk
