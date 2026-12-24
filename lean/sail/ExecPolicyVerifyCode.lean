import ExecPolicyEntry
import SourceOperand
import RegScript.RV.Transfer

/-! The packed VERIFY path calls rs_operand, charges the span
  in eight-byte units, and tests bytes until the first nonzero. -/
namespace RegScript.RV64.SailProof.PolicyOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel source operand addr p len : Nat}
  {sel : UInt8} {bs : List UInt8}

def verifyArgs (op : Alu) (w : Registers) :=
  put (put (put w 12 (op.plus (w 2) 16)) 10 (op.plus (w 8) 0)) 11 (op.plus (w 19) 0)

def costRegs (op : Alu) (w : Registers) (n left : Nat) :=
  let t := put (put w 10 n) 11 left
  put (put t 12 (op.plus n 7)) 12 (op.right (op.plus n 7) 3)

def chargedRegs (op : Alu) (w : Registers) (spent : Nat) :=
  let t := put (put w 13 (op.signed 32 spent)) 11 (op.subWord (w 11) (w 12))
  put t 12 (op.plus (t 13) (w 12))

def truthRegs (op : Alu) (w : Registers) (pool ptr : Nat) :=
  put (put (put (put w 11 (op.plus 0 0)) 13 pool) 14 ptr) 15 (op.plus 0 128)

def byteRegs (op : Alu) (w : Registers) (b : Nat) :=
  put (put (put w 12 (op.plus (w 14) (w 11))) 16 b) 11 (op.plus (w 11) 1)

structure VerifyCode (code : List Insn) (policy operand : Nat) : Prop where
  setup : ∀ op w, runSegment code op 5 (policy+139) w =
    runSegment code op 2 (policy+142) (verifyArgs op w)
  call : Replay.callTarget code (policy+142) = some (address operand)
  room : address (policy+144) < 2^64
  status : ∀ w, runSegment code rv 1 (policy+144) w =
    if w 10 = 0 then .tail (address (policy+987)) w else .tail (address (policy+145)) w
  cost : ∀ op w, runSegment code op 5 (policy+145) w =
    .read 8 (op.plus (w 2) 24) fun n =>
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := costRegs op w n left
      if left < t 12 then .tail (address (policy+987)) t else .tail (address (policy+150)) t
  debit : ∀ op w, runSegment code op 6 (policy+150) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
      let t := chargedRegs op w spent
      .write 4 (op.plus (w 8) 16) (op.low (t 12)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 11)) <|
        if w 10 = 0 then .tail (address (policy+597)) t else .tail (address (policy+156)) t
  init : ∀ op w, runSegment code op 5 (policy+156) w =
    .read 8 (op.plus (w 8) 352) fun pool =>
    .read 8 (op.plus (w 2) 16) fun ptr =>
      .tail (address (policy+162)) (truthRegs op w pool ptr)
  limit : ∀ w, runSegment code rv 1 (policy+161) w =
    if w 10 = w 11 then .tail (address (policy+597)) w else .tail (address (policy+162)) w
  byte : ∀ op w, runSegment code op 4 (policy+162) w =
    .read 1 (op.plus (op.plus (w 14) (w 11)) 0) fun b =>
      let t := byteRegs op w b
      if b = 0 then .tail (address (policy+161)) t else .tail (address (policy+166)) t
  sign : ∀ op w, runSegment code op 2 (policy+166) w =
    let t := put w 12 (op.plus 0 1)
    if w 16 ≠ w 15 then .tail (address (policy+598)) t else .tail (address (policy+168)) t
  packed : ∀ w, runSegment code rv 1 (policy+168) w =
    if w 13 ≠ 0 then .tail (address (policy+598)) w else .tail (address (policy+169)) w
  zero : ∀ op w, runSegment code op 1 (policy+597) w =
    .tail (address (policy+598)) (put w 12 (op.plus 0 0))
  verify : ∀ op w, runSegment code op 2 (policy+598) w =
    let t := put w 10 (op.plus 0 19)
    if w 18 = t 10 then .tail (address (policy+988)) t else .tail (address (policy+600)) t
  fail : ∀ op w, runSegment code op 1 (policy+987) w =
    .tail (address (policy+988)) (put w 12 (op.plus 0 0))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp
