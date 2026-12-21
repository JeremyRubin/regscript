import RegScript.Nano.Segments.LiteralSource
import RegScript.Nano.Program.FramedPolicy
import RegScript.Nano.Operand.Bounds

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkFields
open ReleaseMachine OperandFrame

def splitValue (v : Bytes) (off width count : Nat) : Bytes :=
  (List.range count).map fun i => (VM.field (VM.unsigned v) (8*v.length) (off+i*width) width).toUInt8

theorem paidWrite (dst cost : Nat) (v : Bytes) (st : State) :
    FramedPolicy.finish (((do debit cost; ReleaseMachine.write dst v) : Op Unit) {st with code:=[]})=
      (WalkMeter.chargeState {st with code:=[]} cost 0).bind (fun paid => (ReleaseMachine.write dst v paid).map Prod.snd) := by
  by_cases enough : cost≤st.remaining
  all_goals simp only [FramedPolicy.finish,bind,StateT.bind,pure,debit,WalkMeter.chargeState,
      WalkMeter.paid,enough,↓reduceIte,Option.bind_some,Option.bind_none,guard,
      failure,WalkPayload.frameResult,List.isEmpty_nil,Nat.add_zero]
  all_goals first | rfl | exact bind_pure_comp (m:=Option) Prod.snd _

set_option linter.unusedSimpArgs false in
/-- DIGITS reads one ordinary selector, then consumes the start, field
width and count bytes and pays one unit for each emitted digit. -/
theorem digitsSource (host : Host) (os : List Nat) (pc : Nat) (h sel off width count : UInt8) (st : State)
    (family_ : h.toNat/16=9) (fit : StoreFrame.fits bs cs st) :
    ordinary host os pc h [sel,off,width,count] st=
      (ReleaseMachine.source os.head? sel {st with code:=[off,width,count]}).bind fun a =>
        if 0<width.toNat ∧ width.toNat≤8 ∧ 0<count.toNat ∧ count.toNat≤64 ∧ off.toNat+width.toNat*count.toNat≤8*a.1.length then
          (WalkMeter.chargeState {a.2 with code:=[]} count.toNat 0).bind fun t =>
            (ReleaseMachine.write (h.toNat%16) (splitValue a.1 off.toNat width.toNat count.toNat) t).map Prod.snd
        else none := by
  have fam : (ReleaseMachine.family h).val=9 := family_
  have op : execute host os pc h=ReleaseMachine.digits false os.head? (h.toNat%16) := by
    simp [execute,fam,CSource.BaseExec.wire,baseTarget]
  rw [ordinary,op]
  let start := {st with code:=[off,width,count]}
  have lifted {α} (v : Option α) (s : State) : (liftM v : Op α) s=v.map (fun a => (a,s)) := by cases v <;> rfl
  simp only [ReleaseMachine.digits,readValue,CSource.ReleaseEffects.operand_eq,ReleaseWords.operand,CSource.ReleaseEffects.choose_eq,effects,bind,StateT.bind]
  change FramedPolicy.finish ((ReleaseMachine.source os.head? sel start).bind _)=_
  cases src : ReleaseMachine.source os.head? sel start with
  | none => rfl
  | some pair =>
    obtain ⟨x,t⟩ := pair
    have code : t.code=[off,width,count] := congrArg State.code (sourceResult start fit os.head? sel x t src).2
    simp only [Option.bind_some,StateT.bind,codeByte,code,pure,lifted]
    change FramedPolicy.finish (((digitsOut false x off.toNat width count.toNat).map (fun v => (v,{t with code:=[]}))).bind (fun p => ((do debit count.toNat; ReleaseMachine.write (h.toNat%16) p.1) : Op Unit) p.2))=_
    by_cases ok : 0<width.toNat ∧ width.toNat≤8 ∧ 0<count.toNat ∧ count.toNat≤64 ∧ off.toNat+width.toNat*count.toNat≤8*x.length
    · have result : digitsOut false x off.toNat width count.toNat=some (splitValue x off.toNat width.toNat count.toNat) := by
        simp [digitsOut,splitValue,guard,show 1≤width.toNat from ok.1, show 1≤count.toNat from ok.2.2.1,ok]
      simp only [result,Option.map_some,Option.bind_some,if_pos ok]
      exact paidWrite _ _ _ t
    · have bad : ¬(1≤width.toNat ∧ width.toNat≤8 ∧ 1≤count.toNat ∧ count.toNat≤64 ∧ off.toNat+width.toNat*count.toNat≤8*x.length) := ok
      have failed : digitsOut false x off.toNat width count.toNat=none := by
        unfold digitsOut; simp only [guard,if_neg bad]; rfl
      rw [failed,if_neg ok];rfl

end RegScript.NanoBase.WalkFields
