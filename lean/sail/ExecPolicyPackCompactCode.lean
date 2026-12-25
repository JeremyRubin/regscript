import ExecPolicyVerifyCharge
import ExecPolicyPairFetch

/-! The compact serializer reuses the output buffer at sp+560.
  All eight source bytes are loaded before the first store. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pack

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def octets (op : Alu) (sp : Nat)
    (next : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Trace) : Trace :=
  .read 8 (op.plus sp 16) fun p =>
  .read 1 (op.plus p 0) fun a =>
  .read 1 (op.plus p 1) fun b =>
  .read 1 (op.plus p 2) fun c =>
  .read 1 (op.plus p 3) fun d =>
  .read 1 (op.plus p 4) fun e =>
  .read 1 (op.plus p 5) fun f =>
  .read 1 (op.plus p 6) fun g =>
  .read 1 (op.plus p 7) fun h =>
    next p a b c d e f g h

def assemble (op : Alu) (w : Registers) (p a b c d e f g h : Nat) :=
  let u := put (put (put (put (put w 10 p) 11 a) 12 b) 13 c) 14 d
  let u := put (put u 11 (op.left a 16)) 12 (op.left b 8)
  let u := put u 11 (op.join (u 12) (u 11))
  let u := put u 11 (op.join (u 11) c)
  let u := put (put (put (put u 12 e) 15 f) 16 g) 13 h
  let u := put (put u 14 (op.left d 8)) 15 (op.left f 8)
  let u := put u 11 (op.left (u 11) 16)
  let u := put u 14 (op.join (u 11) (u 14))
  let u := put u 12 (op.join (u 14) e)
  let u := put u 12 (op.left (u 12) 16)
  let u := put u 12 (op.join (u 12) (u 15))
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
  let t := put (put w 11 (op.plus (w 2) 561)) 12 (op.plus (w 2) 560)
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
  size : ∀ w, runSegment code rv 3 (policy+297) w =
    .read 8 (rv.plus (w 2) 24) fun len =>
      let t := put (put w 10 len) 11 8
      if len ≠ 8 then .tail (address (policy+987)) t else .tail (address (policy+300)) t
  word : ∀ op w, runSegment code op 23 (policy+300) w =
    octets op (w 2) fun p a b c d e f g h =>
      .tail (address (policy+323)) (assemble op w p a b c d e f g h)
  threshold : ∀ w, runSegment code rv 2 (policy+323) w =
    if 252 < w 10 then .tail (address (policy+889)) (put w 15 252)
    else .tail (address (policy+325)) (put w 15 252)
  tiny : ∀ w, runSegment code rv 3 (policy+325) w =
    .write 1 (rv.plus (w 2) 560) (rv.byte (w 13)) (
      .tail (address (policy+983)) (put w 13 1))
  high : ∀ w, runSegment code rv 1 (policy+889) w =
    if w 14 = 0 then .tail (address (policy+964)) w else .tail (address (policy+890)) w
  nine : ∀ w, runSegment code rv 2 (policy+890) w =
    .tail (address (policy+965)) (put w 13 9)
  five : ∀ w, runSegment code rv 1 (policy+964) w =
    .tail (address (policy+965)) (put w 13 5)
  low : ∀ w, runSegment code rv 1 (policy+965) w =
    if w 12 ≠ 0 then .tail (address (policy+969)) w else .tail (address (policy+966)) w
  three : ∀ op w, runSegment code op 3 (policy+966) w =
    .tail (address (policy+975)) (put (put w 13 (op.plus 0 3)) 11 (op.plus 0 (2^64-3)))
  large : ∀ op w, runSegment code op 6 (policy+969) w =
    .tail (address (policy+975)) (marker op w)
  tag : ∀ op w, runSegment code op 4 (policy+975) w =
    .write 1 (op.plus (w 2) 560) (op.byte (w 11)) (
      .tail (address (policy+979)) (bounds op w))
  emit : ∀ op w, runSegment code op 4 (policy+979) w =
    .write 1 (op.plus (w 11) 0) (op.byte (w 10)) (
      let t := digit op w
      if t 11 ≠ w 12 then .tail (address (policy+979)) t
      else .tail (address (policy+983)) t)
  price : ∀ op w, runSegment code op 4 (policy+983) w =
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := compactPrice op w left
      if left ≥ t 11 then .tail (address (policy+996)) t else .tail (address (policy+987)) t
  pay : ∀ op w, runSegment code op 7 (policy+996) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
      let t := compactPaid op w spent
      .write 4 (op.plus (w 8) 16) (op.low (t 11)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 10)) <|
        .tail (address (policy+839)) (put t 12 (op.plus (w 2) 560))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pack
