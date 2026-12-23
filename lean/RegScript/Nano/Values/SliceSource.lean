import RegScript.Nano.Values.DigitsSource
import RegScript.Nano.Values.FieldDigits

namespace RegScript.NanoBase.WalkFields
open ReleaseMachine OperandFrame VM

def sliceResult (program : Bytes) (spec : ReleaseSliceFields.Fields) (ord : Option Nat)
    (dst : Nat) (st : State) : Option State := do
  let start ← spec.offset ord
  guard (0 < spec.width ∧ spec.width ≤ 520)
  let paid ← WalkMeter.chargeState {st with code:=[]} (units spec.width) 0
  if spec.program then
    guard (start + spec.length ≤ program.length)
    FramedPolicy.finish (ReleaseMachine.write dst ((program.drop start).take spec.length) paid)
  else
    guard (spec.width ≤ 255)
    let (x,t) ← ReleaseMachine.source ord spec.selector paid
    let out ← sliceOut false x spec.bytes start spec.length spec.width
    FramedPolicy.finish (ReleaseMachine.write dst out t)

private theorem liftValue {α} (v : Option α) (s : State) :
    (liftM v : Op α) s=v.map (fun a => (a,s)) := by cases v <;> rfl

theorem sliceSource (program : Bytes) (form : ReleaseSliceFields.Form) (raw : Bytes)
    (spec : ReleaseSliceFields.Fields) (ord : Option Nat) (dst : Nat) (st : State)
    (size : raw.length = ReleaseSliceFields.size form)
    (decoded : ReleaseSliceFields.decode form raw = some spec) :
    FramedPolicy.finish (ReleaseMachine.slice false program form ord dst {st with code:=raw}) =
      sliceResult program spec ord dst st := by
  have read : ReleaseMachine.takeCode (ReleaseSliceFields.size form) {st with code:=raw} =
      some (raw,{st with code:=[]}) := by
    simp [takeCode,Wire.span,←size]
  simp only [ReleaseMachine.slice, CSource.ReleaseEffects.takeCode_eq, CSource.ReleaseEffects.choose_eq,
    effects,bind,StateT.bind,read,Option.bind_some,liftValue,decoded,Option.map_some,
    sliceResult,Bool.false_eq_true,if_false]
  cases atOffset : spec.offset ord with
  | none => rfl
  | some start =>
    by_cases width : 0 < spec.width ∧ spec.width ≤ 520
    · simp only [Option.map_some,Option.bind_some,guard,if_pos width,pure,StateT.pure]
      cases mode : spec.program with
      | true =>
        by_cases enough : units spec.width ≤ st.remaining <;>
          by_cases room : start + spec.length ≤ program.length <;>
          simp only [WalkMeter.chargeState,WalkMeter.paid,debit,enough,room,↓reduceIte,
            Option.bind_some,Option.bind_none,pure,StateT.pure,bind,StateT.bind,failure,StateT.failure,Nat.add_zero] <;> rfl
      | false =>
        by_cases cap : spec.width ≤ 255
        · have narrow : spec.width.toUInt8.toNat = spec.width := by
            change spec.width % 256 = spec.width
            omega
          by_cases enough : units spec.width ≤ st.remaining
          · simp only [Bool.false_eq_true,if_pos cap,narrow,WalkMeter.chargeState,WalkMeter.paid,
              debit,enough,↓reduceIte,Option.bind_some,pure,StateT.pure,bind,StateT.bind,Nat.add_zero]
            cases ReleaseMachine.source ord spec.selector {st with code:=[],remaining:=st.remaining-units spec.width} with
            | none => rfl
            | some x =>
              simp only [Option.bind_some,liftValue]
              cases sliceOut false x.1 spec.bytes start spec.length spec.width <;> rfl
          · simp only [Bool.false_eq_true,if_pos cap,narrow,WalkMeter.chargeState,debit,
              enough,↓reduceIte,Option.bind_some,pure,StateT.pure,bind,StateT.bind];rfl
        · simp only [Bool.false_eq_true,if_false,if_neg cap];cases WalkMeter.chargeState _ _ _ <;> rfl
    · simp only [Option.map_some,Option.bind_some,guard,if_neg width];rfl

theorem shortSource (host : Host) (os : List Nat) (pc : Nat) (h : UInt8) (raw : Bytes)
    (st : State) (spec : ReleaseSliceFields.Fields) (header : h.toNat/16=3) (size : raw.length=3)
    (decoded : ReleaseSliceFields.decode .short raw = some spec) :
    ordinary host os pc h raw st = sliceResult host.program spec os.head? (h.toNat%16) st := by
  have fam : (family h).val=3 := header
  have op : execute host os pc h = ReleaseMachine.slice false host.program .short os.head? (h.toNat%16) := by
    simp [execute,fam,CSource.BaseExec.wire,baseTarget]
  rw [ordinary,op]
  exact sliceSource _ .short _ _ _ _ _ size decoded

theorem extendedSource (host : Host) (os : List Nat) (pc : Nat) (h k : UInt8) (raw : Bytes)
    (st : State) (spec : ReleaseSliceFields.Fields) (header : h.toNat/16=11)
    (form : ReleaseSliceFields.Form) (selected : ReleaseSliceFields.policyForm k = some form)
    (size : raw.length = ReleaseSliceFields.size form)
    (decoded : ReleaseSliceFields.decode form raw = some spec) :
    ordinary host os pc h (k::raw) st = sliceResult host.program spec os.head? (h.toNat%16) st := by
  rw [FramedPolicy.slice _ _ _ _ _ _ _ header form selected]
  exact sliceSource _ form _ _ _ _ _ size decoded

end RegScript.NanoBase.WalkFields
