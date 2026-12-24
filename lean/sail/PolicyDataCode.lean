import ExecPolicyVerifyRun
import Link.Move

/-! The MOVE handler uses the same operand setup as VERIFY. On success
  it reads the span back and passes both words to rs_write_value. -/
namespace RegScript.RV64.SailProof.PolicyOp.Move

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel source operand writer cell p len : Nat}
  {sel : UInt8} {bs : List UInt8} {work : Work}

def priced (op : Alu) (w : Registers) (len left : Nat) :=
  let t := put (put w 13 len) 11 left
  put (put t 10 (op.plus len 7)) 10 (op.right (op.plus len 7) 3)

def paid (op : Alu) (w : Registers) (spent p : Nat) :=
  let t := put (put w 14 (op.signed 32 spent)) 11 (op.subWord (w 11) (w 10))
  put (put t 12 p) 10 (op.plus (t 14) (w 10))

def writeArgs (op : Alu) (w : Registers) :=
  put (put w 10 (op.plus (w 8) 0)) 11 (op.plus (w 9) 0)

structure Code (code : List Insn) (policy operand writer : Nat) : Prop where
  setup : ∀ op w, runSegment code op 5 (policy+377) w =
    runSegment code op 2 (policy+380) (verifyArgs op w)
  call : Replay.callTarget code (policy+380) = some (address operand)
  room : address (policy+382) < 2^64
  status : ∀ w, runSegment code rv 1 (policy+382) w =
    if w 10 = 0 then .tail (address (policy+988)) w else .tail (address (policy+383)) w
  cost : ∀ op w, runSegment code op 5 (policy+383) w =
    .read 8 (op.plus (w 2) 24) fun n =>
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := priced op w n left
      if left < t 10 then .tail (address (policy+987)) t else .tail (address (policy+388)) t
  debit : ∀ op w, runSegment code op 7 (policy+388) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
    .read 8 (op.plus (w 2) 16) fun ptr =>
      let t := paid op w spent ptr
      .write 4 (op.plus (w 8) 16) (op.low (t 10)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 11)) <|
        .tail (address (policy+839)) t
  write : ∀ op w, runSegment code op 4 (policy+839) w =
    runSegment code op 2 (policy+841) (writeArgs op w)
  target : Replay.callTarget code (policy+841) = some (address writer)
  resume : ∀ w, runSegment code rv 1 (policy+843) w = .tail (address (policy+988)) w

structure Handler (text bytes : List Nat) (addr policy operand source writer : Nat) : Prop where
  entry : Entry (loadLinked text 0) policy
  handler : Code (loadLinked text 0) policy operand writer
  reader : SourceOp.OperandCode (loadLinked text 0) operand source
  target : ∀ {domain m}, Link.Rodata domain addr bytes m → Target domain m policy 21 377

theorem Code.finish {ok : Bool} (code : Code (loadLinked text 0) policy operand writer)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+843) w m)
    (frame : Frame domain v w pc m) (result : w 10 = ok.toNat) :
    Answer text domain s v pc m ok := by
  exact frame.answer layout image (hit.then_tail image (by decide) (code.resume w)) result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Move
