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
  setup : ∀ op w, runSegment code op 5 (policy+373) w =
    runSegment code op 2 (policy+376) (verifyArgs op w)
  call : Replay.callTarget code (policy+376) = some (address operand)
  room : address (policy+378) < 2^64
  status : ∀ w, runSegment code rv 1 (policy+378) w =
    if w 10 = 0 then .tail (address (policy+987)) w else .tail (address (policy+379)) w
  next : ∀ w, runSegment code rv 1 (policy+379) w = .tail (address (policy+552)) w
  cost : ∀ op w, runSegment code op 5 (policy+552) w =
    .read 8 (op.plus (w 2) 24) fun n =>
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := priced op w n left
      if left < t 10 then .tail (address (policy+987)) t else .tail (address (policy+557)) t
  debit : ∀ op w, runSegment code op 7 (policy+557) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
    .read 8 (op.plus (w 2) 16) fun ptr =>
      let t := paid op w spent ptr
      .write 4 (op.plus (w 8) 16) (op.low (t 10)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 11)) <|
        .tail (address (policy+838)) t
  write : ∀ op w, runSegment code op 4 (policy+838) w =
    runSegment code op 2 (policy+840) (writeArgs op w)
  target : Replay.callTarget code (policy+840) = some (address writer)
  resume : ∀ w, runSegment code rv 1 (policy+842) w = .tail (address (policy+962)) w
  result : ∀ op w, runSegment code op 2 (policy+962) w =
    .tail (address (policy+988)) (put w 12 (op.plus (w 10) 0))
  fail : ∀ op w, runSegment code op 1 (policy+987) w =
    .tail (address (policy+988)) (put w 12 (op.plus 0 0))

structure Handler (text bytes : List Nat) (addr policy operand source writer : Nat) : Prop where
  entry : Entry (loadLinked text 0) policy
  handler : Code (loadLinked text 0) policy operand writer
  reader : SourceOp.OperandCode (loadLinked text 0) operand source
  target : ∀ {domain m}, Link.Rodata domain addr bytes m → Target domain m policy 21 373

theorem Code.abort (code : Code (loadLinked text 0) policy operand writer)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+987) w m)
    (frame : Frame domain v w pc m) : Answer text domain s v pc m false := by
  have stop := hit.then_tail image (by decide) (code.fail rv w)
  obtain ⟨t, held, result, out⟩ := (frame.put 12 _ (by decide)).finish layout image stop
  exact ⟨_, t, held, result, out⟩

theorem Code.finish {ok : Bool} (code : Code (loadLinked text 0) policy operand writer)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+842) w m)
    (frame : Frame domain v w pc m) (result : w 10 = ok.toNat) :
    Answer text domain s v pc m ok := by
  have next := hit.then_tail image (by decide) (code.resume w)
  have stop := next.then_tail image (by decide) (code.result rv w)
  obtain ⟨t, held, value, out⟩ := (frame.put 12 _ (by decide)).finish layout image stop
  change t 10 = rv.plus (rv.plus (w 10) 0) 0 at value
  rw [result] at value
  exact ⟨_, t, held, value.trans (by cases ok <;> rfl), out⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Move
