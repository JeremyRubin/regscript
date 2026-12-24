import RegScript.Nano.Ordinary.Arm
import RegScript.Nano.Arithmetic.Arm
import RegScript.Nano.Program.FramedPolicy

namespace RegScript.NanoBase.PresentedWalk
open ReleaseMachine OperandFrame WalkArithmetic WalkOrdinary

private theorem ordinaryKind (op : OrdinaryRow.Op) :
    CSource.ReleaseRoute.wireArm (OrdinaryRow.opcode op)=OrdinaryRow.arm op := by
  cases op with
  | bytes k => cases k <;> decide
  | logic k => cases k <;> decide
  | _ => decide

private theorem arithmeticKind (k : UInt8) (yes : handles k.toNat) :
    CSource.ReleaseRoute.wireArm k=.arithmetic := by
  have all : ∀ b : Fin 256,handles b.val → CSource.ReleaseRoute.wireArm b.val.toUInt8=.arithmetic := by
    decide +kernel
  simpa using all ⟨k.toNat,k.toNat_lt⟩ yes

/-- All ordinary ALU kinds at the framed C-source entry point. The
machine receives the kind and its actual program bytes as one slice. -/
theorem sourceValues (s : PresentedFrame.Shape) (bs cs extra : Nat) (short : 8≤bs)
    (ops : TapeWalk.Handlers (size s bs cs extra)) (op : OrdinaryRow.Op) (h : UInt8) (pc len : Nat)
    (f : Frame (size s bs cs extra)) (host : Host) (st : State) (ords : List Nat)
    (header : h.toNat/16=11) (width : len=if OrdinaryRow.binary op then 4 else 3)
    (ready : Ready bs cs ((store s bs cs extra).get f) st ords.head?) (fit : StoreFrame.fits bs cs st)
    (bound : st.remaining<2^32)
    (scalar : op=.size → CandidateProbe.octet ((scanned s bs cs extra).get f) (wire s (pc+2)) ≠ 15) :
    (ControlBranch.eval ((arms s bs cs extra short ops).policy h (OrdinaryRow.opcode op) pc len) f).map
      (fun g => (OrdinaryFrame.observation op bs cs (by omega) (store s bs cs extra)
        (WalkOrdinary.selected op (rowWork s bs cs extra)) {st with code:=[]} g).2) =
      sourceOrdinary host ords pc h (OrdinaryRow.opcode op::operandBytes (ordinaryPorts s bs cs extra) op pc f []) st := by
  let args := operandBytes (ordinaryPorts s bs cs extra) op pc f []
  let t := {st with code:=args}
  have start : Ready bs cs ((store s bs cs extra).get f) t ords.head? :=
    ⟨ArithmeticCall.preservedStore ready.store t rfl rfl,ready.counters,ready.ordinal⟩
  have step := policyOrdinary s bs cs extra short ops op h pc len f host t ords [] start fit bound rfl scalar
  rw [if_pos width] at step
  have other : ReleaseSliceFields.policyForm (OrdinaryRow.opcode op) = none := by
    cases op with
    | bytes k => cases k <;> rfl
    | logic k => cases k <;> rfl
    | _ => rfl
  have plain : ReleaseProduct.handles (OrdinaryRow.opcode op) = false := by
    cases op with
    | bytes k => cases k <;> rfl
    | logic k => cases k <;> rfl
    | _ => rfl
  rw [sourceOrdinary_eq,FramedPolicy.ordinary _ _ _ _ _ _ _ header other plain,ordinaryKind op,←step]
  exact (FramedPolicy.completed _ _ (fun _ => rfl)).symm

theorem sourceArithmetic (s : PresentedFrame.Shape) (bs cs extra : Nat) (short : 8≤bs)
    (ops : TapeWalk.Handlers (size s bs cs extra)) (h k : UInt8) (supported : handles k.toNat)
    (pc len : Nat) (f : Frame (size s bs cs extra)) (host : Host) (st : State) (ords : List Nat)
    (header : h.toNat/16=11) (width : len=if k=32 then 5 else 4)
    (ready : Ready bs cs ((store s bs cs extra).get f) st ords.head?) (bound : st.remaining<2^32) :
    (ControlBranch.eval ((arms s bs cs extra short ops).policy h k pc len) f).map
      (fun g => (MeteredCall.observe false bs cs (by omega) {st with code:=[]} ((arithmetic s bs cs extra).get g)).2) =
      sourceOrdinary host ords pc h (k::operands (decoded (wire s) h k pc ((scanned s bs cs extra).get f)) []) st := by
  let args := operands (decoded (wire s) h k pc ((scanned s bs cs extra).get f)) []
  let t := {st with code:=args}
  have start : Ready bs cs ((store s bs cs extra).get f) t ords.head? :=
    ⟨ArithmeticCall.preservedStore ready.store t rfl rfl,ready.counters,ready.ordinal⟩
  have step := policyArithmetic s bs cs extra short ops h k supported pc len f t ords.head? [] start bound width rfl
  have other : ReleaseSliceFields.policyForm k = none := by
    have all : ∀ b : Fin 256,handles b.val → ReleaseSliceFields.policyForm b.val.toUInt8 = none := by
      decide +kernel
    simpa using all ⟨k.toNat,k.toNat_lt⟩ supported
  have plain : ReleaseProduct.handles k = false := by
    have all : ∀ b : Fin 256,handles b.val → ReleaseProduct.handles b.val.toUInt8 = false := by
      decide +kernel
    simpa using all ⟨k.toNat,k.toNat_lt⟩ supported
  rw [sourceOrdinary_eq,FramedPolicy.ordinary _ _ _ _ _ _ _ header other plain,arithmeticKind k supported]
  change _=FramedPolicy.finish (ReleaseWords.arithmetic (effects ords.head?) k (h.toNat%16) t)
  rw [←step]
  exact (FramedPolicy.completed _ _ (fun _ => rfl)).symm

end RegScript.NanoBase.PresentedWalk
