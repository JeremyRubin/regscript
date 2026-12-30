import ExecPolicyEntry
import SourceOperand
import RegScript.RV.Transfer

/-! The policy truth scans share a four-instruction OR loop. -/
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

def mergeByte (op : Alu) (w : Registers) (acc tmp x : Nat) :=
  put (put (put w tmp x) 10 (op.plus (w 10) 1)) acc (op.join x (w acc))

structure ScanCode (code : List Insn) (start acc tmp limit : Nat) : Prop where
  step : ∀ op w, runSegment code op 4 start w =
    .read 1 (op.plus (w 10) 0) fun x =>
      let t := mergeByte op w acc tmp x
      if t 10 ≠ w limit then .tail (address start) t else .tail (address (start+4)) t

structure VerifyCode (code : List Insn) (policy operand : Nat) : Prop where
  setup : ∀ op w, runSegment code op 5 (policy+142) w =
    runSegment code op 2 (policy+145) (verifyArgs op w)
  call : Replay.callTarget code (policy+145) = some (address operand)
  room : address (policy+147) < 2^64
  status : ∀ w, runSegment code rv 1 (policy+147) w =
    if w 10 = 0 then .tail (address (policy+876)) w else .tail (address (policy+148)) w
  size : ∀ op w, runSegment code op 2 (policy+148) w =
    .read 8 (op.plus (w 2) 24) fun n =>
      let t := put w 12 n
      if n = 0 then .tail (address (policy+577)) t else .tail (address (policy+150)) t
  empty : ∀ op w, runSegment code op 2 (policy+577) w =
    .tail (address (policy+604)) (put w 10 (op.plus 0 0))
  first : ∀ op w, runSegment code op 3 (policy+150) w =
    .read 8 (op.plus (w 2) 16) fun ptr =>
    .read 1 (op.plus ptr 0) fun x =>
      let t := put (put w 10 ptr) 11 x
      if x = 0 then .tail (address (policy+598)) t else .tail (address (policy+153)) t
  yes : ∀ op w, runSegment code op 2 (policy+153) w =
    .tail (address (policy+604)) (put w 10 (op.plus 0 1))
  init : ∀ op w, runSegment code op 1 (policy+598) w =
    .tail (address (policy+599)) (put w 12 (op.plus (w 10) (w 12)))
  loop : ScanCode code (policy+599) 11 13 12
  bit : ∀ op w, runSegment code op 1 (policy+603) w =
    .tail (address (policy+604)) (put w 10 (op.ltU 0 (w 11)))
  verify : ∀ op w, runSegment code op 2 (policy+604) w =
    let t := put w 11 (op.plus 0 19)
    if w 18 = t 11 then .tail (address (policy+876)) t else .tail (address (policy+606)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp
