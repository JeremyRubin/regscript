import ExecPolicyVerifyCharge
import ExecPolicyPairFetch

/-! The compact serializer reuses the output buffer at sp+576.
  All eight source bytes are loaded before the first store. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pack

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- The optimizer schedules the eight byte loads in three orders.
    The continuation receives the most significant digit first. -/
inductive LoadOrder where
  | compact | word | number

def octets (order : LoadOrder) (op : Alu) (sp slot : Nat)
    (next : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Trace) : Trace :=
  .read 8 (op.plus sp slot) fun p =>
  match order with
  | .compact =>
    .read 1 (op.plus p 7) fun a =>
    .read 1 (op.plus p 6) fun b =>
    .read 1 (op.plus p 5) fun c =>
    .read 1 (op.plus p 4) fun d =>
    .read 1 (op.plus p 1) fun g =>
    .read 1 (op.plus p 2) fun f =>
    .read 1 (op.plus p 0) fun h =>
    .read 1 (op.plus p 3) fun e =>
      next p a b c d e f g h
  | .word =>
    .read 1 (op.plus p 4) fun d =>
    .read 1 (op.plus p 5) fun c =>
    .read 1 (op.plus p 6) fun b =>
    .read 1 (op.plus p 7) fun a =>
    .read 1 (op.plus p 0) fun h =>
    .read 1 (op.plus p 1) fun g =>
    .read 1 (op.plus p 2) fun f =>
    .read 1 (op.plus p 3) fun e =>
      next p a b c d e f g h
  | .number =>
    .read 1 (op.plus p 1) fun g =>
    .read 1 (op.plus p 2) fun f =>
    .read 1 (op.plus p 3) fun e =>
    .read 1 (op.plus p 0) fun h =>
    .read 1 (op.plus p 4) fun d =>
    .read 1 (op.plus p 5) fun c =>
    .read 1 (op.plus p 6) fun b =>
    .read 1 (op.plus p 7) fun a =>
      next p a b c d e f g h

def assemble (op : Alu) (w : Registers) (p a b c d e f g h : Nat) :=
  let u := put (put (put (put (put w 10 p) 11 a) 12 b) 13 c) 14 d
  let u := put (put u 11 (op.left a 16)) 12 (op.left b 8)
  let u := put u 11 (op.join (u 12) (u 11))
  let u := put u 11 (op.join (u 11) c)
  let u := put (put (put (put u 15 g) 12 f) 13 h) 10 e
  let u := put (put u 14 (op.left d 8)) 12 (op.left f 8)
  let u := put u 11 (op.left (u 11) 16)
  let u := put u 14 (op.join (u 11) (u 14))
  let u := put u 10 (op.join (u 14) e)
  let u := put u 10 (op.left (u 10) 16)
  let u := put u 12 (op.join (u 10) (u 12))
  let u := put u 11 (op.join (u 12) g)
  let u := put u 11 (op.left (u 11) 8)
  put u 10 (op.join (u 11) h)

def marker (op : Alu) (w : Registers) :=
  let t := put w 12 (2^64-65536)
  let t := put t 11 (op.plus (w 11) (t 12))
  let t := put (put t 12 0xffff000) 12 (op.left 0xffff000 4)
  let t := put t 11 (op.ltU (t 11) (t 12))
  put t 11 (op.xor (t 11) (2^64-1))

def bounds (op : Alu) (w : Registers) :=
  let t := put (put w 11 (op.plus (w 2) 577)) 12 (op.plus (w 2) 576)
  put t 12 (op.plus (t 12) (w 13))

def digit (op : Alu) (w : Registers) :=
  put (put w 11 (op.plus (w 11) 1)) 10 (op.right (w 10) 8)

def compactPrice (op : Alu) (w : Registers) (left : Nat) :=
  let t := put (put w 10 left) 11 (op.plus (w 13) 7)
  put t 11 (op.right (t 11) 3)

def compactPaid (op : Alu) (w : Registers) (spent : Nat) :=
  let t := put w 12 (op.signed 32 spent)
  let t := put t 10 (op.subWord (w 10) (w 11))
  put t 11 (op.plus (t 12) (w 11))

structure Code (code : List Insn) (policy : Nat) : Prop where
  size : ∀ w, runSegment code rv 3 (policy+229) w =
    .read 8 (rv.plus (w 2) 24) fun len =>
      let t := put (put w 10 len) 11 8
      if len ≠ 8 then .tail (address (policy+896)) t else .tail (address (policy+232)) t
  word : ∀ op w, runSegment code op 23 (policy+232) w =
    octets .compact op (w 2) 16 fun p a b c d e f g h =>
      .tail (address (policy+255)) (assemble op w p a b c d e f g h)
  threshold : ∀ w, runSegment code rv 2 (policy+255) w =
    if 252 < w 10 then .tail (address (policy+792)) (put w 15 252)
    else .tail (address (policy+257)) (put w 15 252)
  tiny : ∀ w, runSegment code rv 3 (policy+257) w =
    .write 1 (rv.plus (w 2) 576) (rv.byte (w 13)) (
      .tail (address (policy+892)) (put w 13 1))
  high : ∀ w, runSegment code rv 1 (policy+792) w =
    if w 14 = 0 then .tail (address (policy+873)) w else .tail (address (policy+793)) w
  nine : ∀ w, runSegment code rv 2 (policy+793) w =
    .tail (address (policy+874)) (put w 13 9)
  five : ∀ w, runSegment code rv 1 (policy+873) w =
    .tail (address (policy+874)) (put w 13 5)
  low : ∀ w, runSegment code rv 1 (policy+874) w =
    if w 12 ≠ 0 then .tail (address (policy+878)) w else .tail (address (policy+875)) w
  three : ∀ op w, runSegment code op 3 (policy+875) w =
    .tail (address (policy+884)) (put (put w 13 (op.plus 0 3)) 11 (op.plus 0 (2^64-3)))
  large : ∀ op w, runSegment code op 6 (policy+878) w =
    .tail (address (policy+884)) (marker op w)
  tag : ∀ op w, runSegment code op 4 (policy+884) w =
    .write 1 (op.plus (w 2) 576) (op.byte (w 11)) (
      .tail (address (policy+888)) (bounds op w))
  emit : ∀ op w, runSegment code op 4 (policy+888) w =
    .write 1 (op.plus (w 11) 0) (op.byte (w 10)) (
      let t := digit op w
      if t 11 ≠ w 12 then .tail (address (policy+888)) t
      else .tail (address (policy+892)) t)
  price : ∀ op w, runSegment code op 4 (policy+892) w =
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := compactPrice op w left
      if left ≥ t 11 then .tail (address (policy+905)) t else .tail (address (policy+896)) t
  pay : ∀ op w, runSegment code op 7 (policy+905) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
      let t := compactPaid op w spent
      .write 4 (op.plus (w 8) 16) (op.low (t 11)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 10)) <|
        .tail (address (policy+767)) (put t 12 (op.plus (w 2) 576))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pack
