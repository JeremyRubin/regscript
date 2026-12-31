import RegScript.Nano.Walk.Encoding
import RegScript.Nano.Segments.FrameResult
import RegScript.Nano.Program.FramedPolicy
import RegScript.Nano.Operand.Bounds

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkEncoding
open RowEncoding ReleaseMachine OperandFrame

def publish (op : RowEncoding.Op) (dst : Nat) (input : Bytes) (st : ReleaseMachine.State) : Option ReleaseMachine.State := do
  let value ← result op input
  let paid ← WalkMeter.chargeState st (tariff op input.length value.length) 0
  (ReleaseMachine.write dst value paid).map Prod.snd

def opcode : RowEncoding.Op → UInt8
  | .compact => 44 | .unpack _ => 45 | .pack _ => 46

def format : RowEncoding.Op → Bytes
  | .compact => [] | .pack f | .unpack f => [f.code]

theorem overWidth (op : RowEncoding.Op) (xs : Bytes) (wide : 9<xs.length) : result op xs=none := by
  have eight : xs.length≠8 := by omega
  have le8 : ¬xs.length≤8 := by omega
  have le9 : ¬xs.length≤9 := by omega
  cases op with
  | compact => simp [result,eight,guard]
  | pack fmt => simp [result,eight,guard]
  | unpack fmt => cases fmt <;> simp [result,ReleaseWords.unpack,Format.code,VM.CPolicyWord.decodeBits,le8,le9,guard,failure]

private def encode (op : RowEncoding.Op) (x : Bytes) : ReleaseMachine.Op Bytes := do
  match op with
  | .compact =>
    guard (x.length=8)
    return ReleaseWords.compact (VM.unsigned x.reverse).toUInt64
  | .unpack _ =>
    let value ← liftM (ReleaseWords.unpack (← codeByte) x)
    return ReleaseWords.word value.toNat
  | .pack _ =>
    let tag ← codeByte
    guard (x.length=8)
    liftM (ReleaseWords.pack tag (VM.unsigned x.reverse).toUInt64)

private theorem encoding (op : RowEncoding.Op) (x : Bytes) (st : State) (code : st.code=format op) :
    encode op x st=(result op x).map (fun v => (v,{st with code:=[]})) := by
  have lifted {α} (v : Option α) (s : State) : (liftM v : ReleaseMachine.Op α) s=v.map (fun a => (a,s)) := by
    cases v <;> rfl
  cases op with
  | compact =>
    by_cases width : x.length=8 <;> cases st <;>
      simp_all [encode,result,format,guard,pure,bind,StateT.bind,StateT.pure,failure,StateT.failure]
  | unpack fmt =>
    simp only [format] at code
    simp only [encode,result,bind,StateT.bind,codeByte,code,pure,StateT.pure,Option.bind_some,lifted]
    cases yes : ReleaseWords.unpack fmt.code x <;> rfl
  | pack fmt =>
    simp only [format] at code
    by_cases width : x.length=8 <;>
      simp only [encode,result,bind,StateT.bind,codeByte,code,guard,width,lifted,failure,StateT.failure,pure,StateT.pure,↓reduceIte,Option.bind_none,Option.bind_some]
    all_goals first | rfl | cases yes : ReleaseWords.pack fmt.code (VM.unsigned x.reverse).toUInt64 <;> rfl

private theorem payWrite (op : RowEncoding.Op) (dst : Nat) (x v : Bytes) (st : State) :
    FramedPolicy.finish (((do debit (tariff op x.length v.length); ReleaseMachine.write dst v) :
      ReleaseMachine.Op Unit) {st with code:=[]})=
      (WalkMeter.chargeState {st with code:=[]} (tariff op x.length v.length) 0).bind
        (fun paid => (ReleaseMachine.write dst v paid).map Prod.snd) := by
  by_cases enough : tariff op x.length v.length≤st.remaining
  all_goals simp only [FramedPolicy.finish,bind,StateT.bind,pure,debit,WalkMeter.chargeState,
      WalkMeter.paid,enough,↓reduceIte,Option.bind_some,Option.bind_none,guard,
      failure,WalkPayload.frameResult,List.isEmpty_nil,Nat.add_zero]
  all_goals first | rfl | exact bind_pure_comp (m:=Option) Prod.snd _

private def action (op : RowEncoding.Op) (ord : Option Nat) (dst : Nat) : ReleaseMachine.Op Unit := do
  let x ← ReleaseWords.operand (effects ord)
  let v ← encode op x
  debit (tariff op x.length v.length)
  ReleaseMachine.write dst v

private theorem releaseAction (op : RowEncoding.Op) (host : Host) (os : List Nat) (dst : Nat) :
    runArm false host os (opcode op) dst (CSource.ReleaseRoute.wireArm (opcode op))=action op os.head? dst := by
  have route : runArm false host os (opcode op) dst (CSource.ReleaseRoute.wireArm (opcode op))=
      ReleaseWords.boundary (effects os.head?) (opcode op) dst := by cases op <;> rfl
  rw [route]
  cases op <;> simp [ReleaseWords.boundary,action,encode,opcode,tariff,bind_assoc,effects]


/-- Framing consumes the selector and format. Bank reads may reduce the
balance before conversion; the final write sees an empty operand tape. -/
theorem sourceFrame (op : RowEncoding.Op) (host : Host) (os : List Nat) (off : Nat) (h sel : UInt8)
    (st : State) (family : h.toNat/16=11) (fit : StoreFrame.fits bs cs st) :
    ordinary host os off h (opcode op::sel::format op) st=
      (ReleaseMachine.source os.head? sel {st with code:=format op}).bind
        (fun a => publish op (h.toNat%16) a.1 {a.2 with code:=[]}) := by
  rw [FramedPolicy.ordinary _ _ _ _ (opcode op) _ _ family (by cases op <;> rfl) (by cases op <;> rfl),releaseAction]
  let start := {st with code:=format op}
  let dst := h.toNat%16
  change FramedPolicy.finish ((ReleaseMachine.source os.head? sel start).bind (fun a =>
    (encode op a.1 a.2).bind (fun v => ((debit (tariff op a.1.length v.1.length) *> ReleaseMachine.write dst v.1) : ReleaseMachine.Op Unit) v.2)))=_
  cases first : ReleaseMachine.source os.head? sel start with
  | none => rfl
  | some a =>
    obtain ⟨x,t⟩ := a
    have code : t.code=format op := congrArg State.code (sourceResult start fit os.head? sel x t first).2
    simp only [Option.bind_some,encoding op x t code,publish]
    cases got : result op x with
    | none => rfl
    | some v => exact payWrite op dst x v t

end RegScript.NanoBase.WalkEncoding
