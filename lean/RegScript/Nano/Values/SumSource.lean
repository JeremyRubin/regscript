import RegScript.Nano.Values.DigitsSource
import RegScript.Nano.Values.SumCircuit

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkSum
open ReleaseMachine OperandFrame

def total (v : Bytes) (p : UInt8) := v.foldl (fun n b => addDistance n p b) 0

private theorem pay (dst : Nat) (x : Bytes) (p w : UInt8) (t : State) (bounded : x.length≤64) :
    FramedPolicy.finish (((do debit x.length;let v ← liftM (sumOut false x p w);ReleaseMachine.write dst v) : Op Unit) {t with code:=[]})=
      (WalkMeter.chargeState {t with code:=[]} x.length 0).bind fun paid =>
        (CSource.ReleaseFieldOps.fixed (total x p) w.toNat).bind fun v => (ReleaseMachine.write dst v paid).map Prod.snd := by
  have eq : sumOut false x p w=CSource.ReleaseFieldOps.fixed (total x p) w.toNat := by simp [sumOut,guard,bounded,total,addDistance]
  have nil (s : State) : (liftM (none : Option Bytes) : Op Bytes) s=none := rfl
  cases v : CSource.ReleaseFieldOps.fixed (total x p) w.toNat with
  | none =>
    by_cases enough : x.length≤t.remaining <;>
      simp [eq,v,FramedPolicy.finish,bind,StateT.bind,debit,WalkMeter.chargeState,enough,nil]
  | some result =>
    rw [eq,v]
    exact WalkFields.paidWrite dst x.length result t

set_option linter.unusedSimpArgs false in
theorem sumSource (host : Host) (os : List Nat) (pc : Nat) (h sel p w : UInt8) (st : State)
    (family_ : h.toNat/16=10) (fit : StoreFrame.fits bs cs st) :
    ordinary host os pc h [sel,p,w] st=
      (ReleaseMachine.source os.head? sel {st with code:=[p,w]}).bind fun a =>
        if a.1.length≤64 then
          (WalkMeter.chargeState {a.2 with code:=[]} a.1.length 0).bind fun paid =>
            (CSource.ReleaseFieldOps.fixed (total a.1 p) w.toNat).bind fun v => (ReleaseMachine.write (h.toNat%16) v paid).map Prod.snd
        else none := by
  have fam : (ReleaseMachine.family h).val=10 := family_
  have op : execute host os pc h=ReleaseMachine.sumAbs false os.head? (h.toNat%16) := by
    simp [execute,fam,CSource.BaseExec.wire,baseTarget]
  rw [ordinary,op]
  let start := {st with code:=[p,w]}
  simp only [ReleaseMachine.sumAbs,Bool.false_eq_true,if_false,readValue,CSource.ReleaseEffects.operand_eq,ReleaseWords.operand,CSource.ReleaseEffects.choose_eq,effects,bind]
  change FramedPolicy.finish ((ReleaseMachine.source os.head? sel start).bind _)=_
  cases src : ReleaseMachine.source os.head? sel start with
  | none => rfl
  | some pair =>
    obtain ⟨x,t⟩ := pair
    have code : t.code=[p,w] := congrArg State.code (sourceResult start fit os.head? sel x t src).2
    simp only [Option.bind_some,StateT.bind,codeByte,code,pure]
    by_cases ok : x.length≤64
    · simp only [guard,if_pos ok,pure]
      exact pay _ x p w t ok
    · simp only [guard,if_neg ok];rfl

end RegScript.NanoBase.WalkSum
