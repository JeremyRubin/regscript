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
  setup : ∀ op w, runSegment code op 5 (policy+146) w =
    runSegment code op 2 (policy+149) (verifyArgs op w)
  call : Replay.callTarget code (policy+149) = some (address operand)
  room : address (policy+151) < 2^64
  status : ∀ w, runSegment code rv 1 (policy+151) w =
    if w 10 = 0 then .tail (address (policy+897)) w else .tail (address (policy+152)) w
  size : ∀ op w, runSegment code op 2 (policy+152) w =
    .read 8 (op.plus (w 2) 24) fun n =>
      let t := put w 12 n
      if n = 0 then .tail (address (policy+570)) t else .tail (address (policy+154)) t
  empty : ∀ op w, runSegment code op 2 (policy+570) w =
    .tail (address (policy+624)) (put w 10 (op.plus 0 0))
  first : ∀ op w, runSegment code op 3 (policy+154) w =
    .read 8 (op.plus (w 2) 16) fun ptr =>
    .read 1 (op.plus ptr 0) fun x =>
      let t := put (put w 10 ptr) 11 x
      if x = 0 then .tail (address (policy+618)) t else .tail (address (policy+157)) t
  yes : ∀ op w, runSegment code op 2 (policy+157) w =
    .tail (address (policy+624)) (put w 10 (op.plus 0 1))
  init : ∀ op w, runSegment code op 1 (policy+618) w =
    .tail (address (policy+619)) (put w 12 (op.plus (w 10) (w 12)))
  loop : ScanCode code (policy+619) 11 13 12
  bit : ∀ op w, runSegment code op 1 (policy+623) w =
    .tail (address (policy+624)) (put w 10 (op.ltU 0 (w 11)))
  verify : ∀ op w, runSegment code op 2 (policy+624) w =
    let t := put w 11 (op.plus 0 19)
    if w 18 = t 11 then .tail (address (policy+897)) t else .tail (address (policy+626)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp
