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
  let t := put (put (put (put (put w 10 p) 11 a) 13 b) 14 c) 15 d
  let t := put (put t 11 (op.left a 16)) 13 (op.left b 8)
  let t := put t 11 (op.join (t 13) (t 11))
  let t := put (put (put (put t 13 e) 16 f) 17 g) 10 h
  let t := put (put t 15 (op.left d 24)) 13 (op.left e 16)
  let t := put t 13 (op.join (t 15) (t 13))
  let t := put t 11 (op.join (t 11) c)
  let t := put t 16 (op.left f 8)
  let t := put t 11 (op.left (t 11) 32)
  let t := put t 11 (op.join (t 11) (t 13))
  let t := put t 13 (op.join (t 16) g)
  let t := put t 11 (op.join (t 13) (t 11))
  let t := put t 11 (op.left (t 11) 8)
  put t 11 (op.join (t 11) h)

def counted (op : Alu) (w : Registers) :=
  put (put w 13 (op.right (w 13) 8)) 10 (op.plus (w 10) 1)

def beginWord (op : Alu) (w : Registers) :=
  let t := put (put w 14 (op.plus 0 0)) 15 (op.plus (w 10) 1)
  let t := put (put t 13 (op.plus (w 10) 2)) 16 (op.plus 0 1)
  put (put t 17 (op.plus (w 2) 560)) 5 (op.plus 0 (2^64-2))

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
  size : ∀ w, runSegment code rv 3 (policy+892) w =
    .read 8 (rv.plus (w 2) 24) fun len =>
      let t := put (put w 10 len) 11 8
      if len ≠ 8 then .tail (address (policy+987)) t else .tail (address (policy+895)) t
  word : ∀ op w, runSegment code op 23 (policy+895) w =
    octets op (w 2) fun p a b c d e f g h =>
      .tail (address (policy+918)) (gather op w p a b c d e f g h)
  select : ∀ w, runSegment code rv 1 (policy+918) w =
    if w 12 = 0 then .tail (address (policy+1131)) w else .tail (address (policy+919)) w
  empty : ∀ w, runSegment code rv 1 (policy+919) w =
    if w 11 = 0 then .tail (address (policy+1142)) w else .tail (address (policy+920)) w
  init : ∀ op w, runSegment code op 2 (policy+920) w =
    .tail (address (policy+922)) (put (put w 10 (op.plus 0 (2^64-2))) 13 (op.plus (w 11) 0))
  count : ∀ op w, runSegment code op 3 (policy+922) w =
    let t := counted op w
    if t 13 ≠ 0 then .tail (address (policy+922)) t else .tail (address (policy+925)) t
  begin : ∀ op w, runSegment code op 7 (policy+925) w =
    .tail (address (policy+939)) (beginWord op w)
  emit : ∀ op w, runSegment code op 7 (policy+932) w =
    let t := emitWord op w
    .write 1 (op.plus (t 6) 0) (op.byte (w 11))
      (if t 10 = w 5 then .tail (address (policy+1135)) t else .tail (address (policy+939)) t)
  index : ∀ op w, runSegment code op 2 (policy+939) w =
    let t := put w 6 (op.plus (w 14) 0)
    if w 12 = w 16 then .tail (address (policy+932)) t else .tail (address (policy+941)) t
  reverse : ∀ op w, runSegment code op 2 (policy+941) w =
    .tail (address (policy+932)) (put w 6 (op.plus (w 15) 0))
  args : ∀ op w, runSegment code op 1 (policy+1131) w =
    .tail (address (policy+1132)) (put w 10 (op.plus (w 2) 560))
  call : Replay.callTarget code (policy+1132) = some (address helper)
  resume : ∀ op w, runSegment code op 1 (policy+1134) w =
    .tail (address (policy+1135)) (put w 13 (op.plus (w 10) 0))
  price : ∀ op w, runSegment code op 4 (policy+1135) w =
    .tail (address (policy+1144)) (wordPrice op w)
  zero : ∀ w, runSegment code rv 2 (policy+1142) w =
    .tail (address (policy+1144)) (put (put w 13 0) 10 1)
  check : ∀ op w, runSegment code op 2 (policy+1144) w =
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := put w 11 left
      if left < w 10 then .tail (address (policy+987)) t else .tail (address (policy+1146)) t
  pay : ∀ op w, runSegment code op 7 (policy+1146) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
      let t := wordPaid op w spent
      .write 4 (op.plus (w 8) 16) (op.low (t 10)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 11)) <|
        .tail (address (policy+839)) (put t 12 (op.plus (w 2) 560))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pack
