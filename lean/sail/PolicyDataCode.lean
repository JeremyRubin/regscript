import ExecPolicyVerifyRun
import Link.Move

/-! The scalar JOIN copy kernel uses the same operand setup as VERIFY. On success
  it reads the span back and passes both words to rs_write_value. -/
namespace RegScript.RV64.SailProof.PolicyOp.Move

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel source operand writer cell p len : Nat}
  {sel : UInt8} {bs : List UInt8} {work : Work}

def writeArgs (op : Alu) (w : Registers) :=
  put (put w 10 (op.plus (w 8) 0)) 11 (op.plus (w 9) 0)

structure Code (code : List Insn) (policy operand writer : Nat) : Prop where
  setup : ∀ op w, runSegment code op 5 (policy+443) w =
    runSegment code op 2 (policy+446) (verifyArgs op w)
  call : Replay.callTarget code (policy+446) = some (address operand)
  room : address (policy+448) < 2^64
  status : ∀ w, runSegment code rv 1 (policy+448) w =
    if w 10 = 0 then .tail (address (policy+886)) w else .tail (address (policy+449)) w
  payload : ∀ op w, runSegment code op 3 (policy+449) w =
    .read 8 (op.plus (w 2) 16) fun ptr =>
    .read 8 (op.plus (w 2) 24) fun len =>
      .tail (address (policy+756)) (put (put w 12 ptr) 13 len)
  write : ∀ op w, runSegment code op 4 (policy+756) w =
    runSegment code op 2 (policy+758) (writeArgs op w)
  target : Replay.callTarget code (policy+758) = some (address writer)
  resume : ∀ w, runSegment code rv 1 (policy+760) w = .tail (address (policy+886)) w

structure Handler (text bytes : List Nat) (addr policy operand source writer : Nat) : Prop where
  entry : Entry (loadLinked text 0) policy
  handler : Code (loadLinked text 0) policy operand writer
  reader : SourceOp.OperandCode (loadLinked text 0) operand source
  target : ∀ {domain m}, Link.Rodata domain addr bytes m → Target domain m policy 21 443

theorem Code.finish {ok : Bool} (code : Code (loadLinked text 0) policy operand writer)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+760) w m)
    (frame : Frame domain v w pc m) (result : w 10 = ok.toNat) :
    Answer text domain s v pc m ok := by
  exact frame.answer layout image (hit.then_tail image (by decide) (code.resume w)) result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Move
