import ExecPolicyVerifyCharge
import VerifierTake

/-! LOAD32 debits one unit before the stream take. The loop reads
  four bytes backwards, producing a little-endian unsigned word. -/
namespace RegScript.RV64.SailProof.PolicyOp.Load32

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def debited (op : Alu) (w : Registers) (spent : Nat) :=
  let t := put w 11 (op.signed 32 spent)
  put (put t 10 (op.plus (w 10) (2^64-1))) 11 (op.plus (t 11) 1)

def args (op : Alu) (w : Registers) :=
  let t := put (put w 10 (op.plus (w 8) 40)) 11 (op.plus 0 4)
  put t 12 (op.plus (w 2) 16)

def init (op : Alu) (w : Registers) (p : Nat) :=
  let first := op.plus p (2^64-1)
  let t := put (put w 10 (op.plus 0 0)) 11 p
  put (put t 11 first) 12 (op.plus first (w 12))

def advance (op : Alu) (w : Registers) (b : Nat) :=
  let high := op.left (w 10) 8
  let t := put (put w 13 b) 10 high
  put (put t 12 (op.plus (w 12) (2^64-1))) 10 (op.join high b)

structure Code (code : List Insn) (policy take : Nat) : Prop where
  balance : ∀ op w, runSegment code op 2 (policy+42) w =
    .read 4 (op.plus (w 8) 20) fun n =>
      let x := op.signed 32 n
      if x = 0 then .tail (address (policy+855)) (put w 10 x)
      else .tail (address (policy+44)) (put w 10 x)
  debit : ∀ op w, runSegment code op 5 (policy+44) w =
    .read 4 (op.plus (w 8) 16) fun n =>
      let t := debited op w n
      .write 4 (op.plus (w 8) 16) (op.low (t 11)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 10)) <|
        .tail (address (policy+49)) t
  setup : ∀ op w, runSegment code op 3 (policy+49) w =
    .tail (address (policy+52)) (args op w)
  call : Replay.callTarget code (policy+52) = some (address take)
  status : ∀ w, runSegment code rv 1 (policy+54) w =
    if w 10 = 0 then .tail (address (policy+855)) w else .tail (address (policy+55)) w
  size : ∀ op w, runSegment code op 2 (policy+55) w =
    .read 8 (op.plus (w 2) 24) fun len =>
      if len = 0 then .tail (address (policy+678)) (put w 12 len)
      else .tail (address (policy+57)) (put w 12 len)
  pointer : ∀ op w, runSegment code op 4 (policy+57) w =
    .read 8 (op.plus (w 2) 16) fun p =>
      .tail (address (policy+61)) (init op w p)
  byte : ∀ op w, runSegment code op 5 (policy+61) w =
    .read 1 (op.plus (w 12) 0) fun b =>
      let t := advance op w b
      if t 12 ≠ w 11 then .tail (address (policy+61)) t else .tail (address (policy+66)) t
  jump : ∀ w, runSegment code rv 1 (policy+66) w = .tail (address (policy+679)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Load32
