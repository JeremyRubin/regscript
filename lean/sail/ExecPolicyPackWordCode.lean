import ExecPolicyPackCompactBytes
import ExecPolicyUnpackHelpers

/-! Signed PACK calls the script-number helper. Unsigned PACK
  counts magnitude bytes, then writes from either end of the
  resulting span. Both paths meet at the same debit. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pack

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

def gather (op : Alu) (w : Registers) (p a b c d e f g h : Nat) :=
  let t := put (put (put (put (put w 10 p) 11 d) 13 c) 14 b) 15 a
  let t := put (put (put (put t 16 h) 17 g) 5 f) 10 e
  let t := put (put t 15 (op.left a 16)) 14 (op.left b 8)
  let t := put t 14 (op.join (t 14) (t 15))
  let t := put (put t 11 (op.left d 24)) 10 (op.left e 16)
  let t := put t 10 (op.join (t 11) (t 10))
  let t := put t 13 (op.join (t 14) c)
  let t := put t 5 (op.left f 8)
  let t := put t 13 (op.left (t 13) 32)
  let t := put t 10 (op.join (t 13) (t 10))
  let t := put t 11 (op.join (t 5) g)
  let t := put t 10 (op.join (t 11) (t 10))
  let t := put t 10 (op.left (t 10) 8)
  put t 11 (op.join (t 10) h)

def counted (op : Alu) (w : Registers) :=
  put (put w 13 (op.right (w 13) 8)) 10 (op.plus (w 10) 1)

def beginWord (op : Alu) (w : Registers) :=
  let t := put (put w 14 (op.plus 0 0)) 15 (op.plus (w 10) 1)
  let t := put (put t 13 (op.plus (w 10) 2)) 16 (op.plus 0 1)
  put (put t 17 (op.plus (w 2) 576)) 5 (op.plus 0 (2^64-2))

def emitWord (op : Alu) (w : Registers) :=
  let t := put (put w 6 (op.plus (w 17) (w 6))) 14 (op.plus (w 14) 1)
  let t := put (put t 10 (op.plus (w 10) (2^64-1))) 11 (op.right (w 11) 8)
  put t 15 (op.plus (w 15) (2^64-1))

def wordPrice (op : Alu) (w : Registers) :=
  let t := put w 10 (op.ltU (w 13) 9)
  let t := put t 10 (op.xor (t 10) 1)
  put t 10 (op.plus (t 10) 1)

def wordPaid (op : Alu) (w : Registers) (spent : Nat) :=
  let t := put (put w 12 (op.signed 32 spent)) 11 (op.subWord (w 11) (w 10))
  put t 10 (op.plus (t 12) (w 10))

structure WordCode (code : List Insn) (policy helper : Nat) : Prop where
  size : ∀ w, runSegment code rv 3 (policy+784) w =
    .read 8 (rv.plus (w 2) 24) fun len =>
      let t := put (put w 10 len) 11 8
      if len ≠ 8 then .tail (address (policy+885)) t else .tail (address (policy+787)) t
  word : ∀ op w, runSegment code op 23 (policy+787) w =
    octets .word op (w 2) 16 fun p a b c d e f g h =>
      .tail (address (policy+810)) (gather op w p a b c d e f g h)
  select : ∀ w, runSegment code rv 1 (policy+810) w =
    if w 12 = 0 then .tail (address (policy+1071)) w else .tail (address (policy+811)) w
  empty : ∀ w, runSegment code rv 1 (policy+811) w =
    if w 11 = 0 then .tail (address (policy+1094)) w else .tail (address (policy+812)) w
  init : ∀ op w, runSegment code op 2 (policy+812) w =
    .tail (address (policy+814)) (put (put w 10 (op.plus 0 (2^64-2))) 13 (op.plus (w 11) 0))
  count : ∀ op w, runSegment code op 3 (policy+814) w =
    let t := counted op w
    if t 13 ≠ 0 then .tail (address (policy+814)) t else .tail (address (policy+817)) t
  begin : ∀ op w, runSegment code op 7 (policy+817) w =
    .tail (address (policy+831)) (beginWord op w)
  emit : ∀ op w, runSegment code op 7 (policy+824) w =
    let t := emitWord op w
    .write 1 (op.plus (t 6) 0) (op.byte (w 11))
      (if t 10 = w 5 then .tail (address (policy+1075)) t else .tail (address (policy+831)) t)
  index : ∀ op w, runSegment code op 2 (policy+831) w =
    let t := put w 6 (op.plus (w 14) 0)
    if w 12 = w 16 then .tail (address (policy+824)) t else .tail (address (policy+833)) t
  reverse : ∀ op w, runSegment code op 2 (policy+833) w =
    .tail (address (policy+824)) (put w 6 (op.plus (w 15) 0))
  args : ∀ op w, runSegment code op 1 (policy+1071) w =
    .tail (address (policy+1072)) (put w 10 (op.plus (w 2) 576))
  call : Replay.callTarget code (policy+1072) = some (address helper)
  resume : ∀ op w, runSegment code op 1 (policy+1074) w =
    .tail (address (policy+1075)) (put w 13 (op.plus (w 10) 0))
  price : ∀ op w, runSegment code op 4 (policy+1075) w =
    .tail (address (policy+1096)) (wordPrice op w)
  zero : ∀ w, runSegment code rv 2 (policy+1094) w =
    .tail (address (policy+1096)) (put (put w 13 0) 10 1)
  check : ∀ op w, runSegment code op 2 (policy+1096) w =
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := put w 11 left
      if left < w 10 then .tail (address (policy+885)) t else .tail (address (policy+1098)) t
  pay : ∀ op w, runSegment code op 8 (policy+1098) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
      let t := wordPaid op w spent
      .write 4 (op.plus (w 8) 16) (op.low (t 10)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 11)) <|
        .tail (address (policy+756)) (put t 12 (op.plus (w 2) 576))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pack
