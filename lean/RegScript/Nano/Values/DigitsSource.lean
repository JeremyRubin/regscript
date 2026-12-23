import RegScript.Nano.Segments.FrameResult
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

/-- Decode the packed selector and dimensions before looking up the
source. Each emitted digit costs one unit. -/
theorem digitsSource (host : Host) (os : List Nat) (pc : Nat) (h hi lo off : UInt8) (st : State)
    (family_ : h.toNat/16=9) (fit : StoreFrame.fits bs cs st) :
    let fields := ReleaseDigitFields.decode hi lo
    let width := fields.width
    let count := fields.count
    ordinary host os pc h [hi,lo,off] st=
      (ReleaseMachine.source os.head? fields.source {st with code:=[]}).bind fun a =>
        if off.toNat+width.toNat*count≤8*a.1.length then
          (WalkMeter.chargeState {a.2 with code:=[]} count 0).bind fun t =>
            (ReleaseMachine.write (h.toNat%16) (splitValue a.1 off.toNat width.toNat count) t).map Prod.snd
        else none := by
  intro fields width count
  let sel := fields.source
  obtain ⟨_,cl,ch,wl,wh⟩ := ReleaseDigitFields.bounds hi lo
  change 1 ≤ count at cl
  change count ≤ 64 at ch
  change 1 ≤ width.toNat at wl
  change width.toNat ≤ 8 at wh
  have fam : (ReleaseMachine.family h).val=9 := family_
  have op : execute host os pc h=ReleaseMachine.digits false os.head? (h.toNat%16) := by
    simp [execute,fam,CSource.BaseExec.wire,baseTarget]
  rw [ordinary,op]
  let start := {st with code:=[]}
  have lifted {α} (v : Option α) (s : State) : (liftM v : Op α) s=v.map (fun a => (a,s)) := by cases v <;> rfl
  simp only [ReleaseMachine.digits,CSource.ReleaseEffects.choose_eq,effects,bind]
  change FramedPolicy.finish ((ReleaseMachine.source os.head? sel start).bind _)=_
  cases src : ReleaseMachine.source os.head? sel start with
  | none => rfl
  | some pair =>
    obtain ⟨x,t⟩ := pair
    have code : t.code=[] := congrArg State.code (sourceResult start fit os.head? sel x t src).2
    have empty : {t with code:=[]} = t := by cases t; simp_all
    simp only [Option.bind_some,StateT.bind,lifted]
    change FramedPolicy.finish (((digitsOut false x off.toNat width count).map (fun v => (v,t))).bind (fun p => ((do debit count; ReleaseMachine.write (h.toNat%16) p.1) : Op Unit) p.2))=_
    by_cases ok : off.toNat+width.toNat*count≤8*x.length
    · have result : digitsOut false x off.toNat width count=some (splitValue x off.toNat width.toNat count) := by
        simp [digitsOut,splitValue,guard,wl,wh,cl,ch,ok]
      simp only [result,Option.map_some,Option.bind_some,if_pos ok]
      simpa only [empty] using paidWrite (h.toNat%16) count (splitValue x off.toNat width.toNat count) t
    · have failed : digitsOut false x off.toNat width count=none := by
        simp [digitsOut,guard,ok,failure]
      rw [failed,if_neg ok];rfl

end RegScript.NanoBase.WalkFields
