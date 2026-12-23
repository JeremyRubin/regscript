import RegScript.Nano.Program.FramedPolicy
import RegScript.Nano.Operand.Bounds
import RegScript.Nano.Mounted.Row
import RegScript.Nano.Meter.MeterCharge

namespace RegScript.NanoBase.WalkCurve
open ReleaseMachine OperandFrame

def checkResult (host : ReleaseMachine.Host) (dst : Nat) (st : State) (pk sig msg : Bytes) : Option State :=
  let (w,fee) := VM.schnorrParams st.curve
  if pk.length=w ∧ sig.length=2*w ∧ msg.length=32 then
    (WalkMeter.chargeState st fee 0).bind fun paid =>
      (host.schnorr st.curve pk sig msg).bind fun v => (ReleaseMachine.write dst (ReleaseWords.predicate v) paid).map Prod.snd
  else none

private theorem chargeWrite (dst cost : Nat) (st : State) (verdict : Unit → Option Bool) (empty : st.code=[]) :
    FramedPolicy.finish (finishSignature dst cost verdict st)=
      (WalkMeter.chargeState st cost 0).bind (fun paid => (verdict ()).bind fun v => (ReleaseMachine.write dst (ReleaseWords.predicate v) paid).map Prod.snd) := by
  by_cases enough : cost≤st.remaining
  · let paid := WalkMeter.paid st cost 0
    have fee : debit cost st=some ((),paid) := by simp [debit,enough,paid,WalkMeter.paid]
    rw [WalkMeter.chargeState,if_pos enough]
    change FramedPolicy.finish ((debit cost st).bind _)=(some paid).bind _
    rw [fee]
    cases check : verdict () with
    | none => rfl
    | some v =>
      change FramedPolicy.finish (ReleaseMachine.write dst (ReleaseWords.predicate v) paid)=(ReleaseMachine.write dst (ReleaseWords.predicate v) paid).map Prod.snd
      cases stored : ReleaseMachine.write dst (ReleaseWords.predicate v) paid with
      | none => rfl
      | some q =>
        obtain ⟨u,next⟩ := q;cases u
        have code : next.code=[] := (congrArg State.code (MountedTrace.writeFields _ _ _ _ stored)).trans empty
        simp [FramedPolicy.finish,code,guard]
  · rw [WalkMeter.chargeState,if_neg enough]
    change FramedPolicy.finish ((debit cost st).bind _)=none
    rw [debit,if_neg enough];rfl

theorem signatureSource (host : ReleaseMachine.Host) (dst : Nat) (st : State) (pk sig msg : Bytes) (empty : st.code=[]) :
    FramedPolicy.finish (ReleaseMachine.signature false host dst st.curve pk sig msg st)=checkResult host dst st pk sig msg := by
  let d := st.curve
  rcases shape : VM.schnorrParams st.curve with ⟨w,cost⟩
  rw [ReleaseMachine.signature,checkResult,shape]
  by_cases dims : pk.length=w ∧ sig.length=2*w ∧ msg.length=32
  · simp only [Bool.false_eq_true,if_false,guard,if_pos dims]
    exact chargeWrite dst cost st (fun _ => host.schnorr st.curve pk sig msg) empty
  · simp [dims,guard,failure,bind,StateT.bind,StateT.failure,FramedPolicy.finish]

private theorem flatFinish (x : Option α) (k : α → Option (Unit × State)) :
    FramedPolicy.finish (x.bind k)=x.bind (fun a => FramedPolicy.finish (k a)) := by cases x <;>rfl

private theorem input_eq (os : List Nat) (sel : UInt8) (rest : Bytes) (st : State) (code : st.code=sel::rest) :
    input false os st=ReleaseMachine.source os.head? sel {st with code:=rest} := by
  change (codeByte st).bind _=_
  rw [codeByte,code];rfl

theorem rawSchnorrSource (host : ReleaseMachine.Host) (os : List Nat) (offset : Nat) (h a b c : UInt8)
    (st : State) (family : h.toNat/16=11) (fit : StoreFrame.fits bs cs st) :
    ReleaseMachine.ordinary host os offset h [36,a,b,c] st=
      (ReleaseMachine.source os.head? a {st with code:=[b,c]}).bind fun x =>
        (ReleaseMachine.source os.head? b {x.2 with code:=[c]}).bind fun y =>
          (ReleaseMachine.source os.head? c {y.2 with code:=[]}).bind fun z =>
            checkResult host (h.toNat%16) z.2 x.1 y.1 z.1 := by
  rw [FramedPolicy.ordinary _ _ _ _ 36 _ _ family rfl rfl]
  change FramedPolicy.finish ((input false os {st with code:=[a,b,c]}).bind _)=_
  rw [flatFinish,input_eq _ _ _ _ rfl]
  cases first : ReleaseMachine.source os.head? a {st with code:=[b,c]} with
  | none => rfl
  | some x =>
    obtain ⟨pk,t⟩ := x
    simp only [Option.bind_some]
    have step := (sourceResult {st with code:=[b,c]} fit _ _ _ _ first).2
    have code : t.code=[b,c] := congrArg State.code step
    change FramedPolicy.finish ((input false os t).bind _)=_
    rw [flatFinish,input_eq os b [c] t code]
    cases second : ReleaseMachine.source os.head? b {t with code:=[c]} with
    | none => rfl
    | some y =>
      obtain ⟨sig,u⟩ := y
      simp only [Option.bind_some]
      have tfit : StoreFrame.fits bs cs {t with code:=[c]} := step ▸ fit
      have secondStep := (sourceResult {t with code:=[c]} tfit _ _ _ _ second).2
      change FramedPolicy.finish ((input false os u).bind _)=_
      rw [flatFinish,input_eq os c [] u (congrArg State.code secondStep)]
      cases third : ReleaseMachine.source os.head? c {u with code:=[]} with
      | none => rfl
      | some z =>
        obtain ⟨msg,v⟩ := z
        have ufit : StoreFrame.fits bs cs {u with code:=[]} := secondStep ▸ tfit
        have last := (sourceResult {u with code:=[]} ufit _ _ _ _ third).2
        exact signatureSource host _ v pk sig msg (congrArg State.code last)

end RegScript.NanoBase.WalkCurve
