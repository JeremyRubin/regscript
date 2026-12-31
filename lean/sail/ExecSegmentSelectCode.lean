import ExecSegmentChargeCode
import RegScript.RV.Transfer

/-! Both loops read a selector, pass the local count by address and
  only decrement their remaining input count on a successful append. -/
namespace RegScript.RV64.SailProof.SegmentOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def readTag (op : Alu) (w : Registers) (ptr b : Nat) :=
  let t := put (put w 11 ptr) 12 (op.plus (w 10) 1)
  put (put t 10 (op.plus ptr (w 10))) 11 b

def appendArgs (op : Alu) (route : Route) (w : Registers) :=
  let t := put (put w 13 (op.plus (w 2) route.form.delta)) 10 (op.plus (w 8) 0)
  put t 12 (op.plus (w route.parts) 0)

structure SelectCode (code : List Insn) (start appendPC : Nat) (route : Route) : Prop where
  check : ∀ op w, runSegment code op 3 (start+25) w =
    .read 8 (op.plus (w route.reader) 8) fun len =>
    .read 8 (op.plus (w route.reader) 16) fun pos =>
      let t := put (put w 11 len) 10 pos
      if pos = len then .tail (address (start+route.form.fail)) t else .tail (address (start+28)) t
  select : ∀ op w, runSegment code op 5 (start+28) w =
    .read 8 (op.plus (w route.reader) 0) fun ptr =>
    .write 8 (op.plus (w route.reader) 16) (op.plus (w 10) 1) <|
    .read 1 (op.plus (op.plus ptr (w 10)) 0) fun b =>
      .tail (address (start+33)) (readTag op w ptr b)
  args : ∀ op w, runSegment code op 3 (start+33) w =
    .tail (address (start+36)) (appendArgs op route w)
  call : RV64.Replay.callTarget code (start+36) = some (address appendPC)
  test : ∀ op w, runSegment code op 1 (start+38) w =
    if w 10 = 0 then .tail (address (start+route.form.ret)) w else .tail (address (start+39)) w
  step : ∀ op w, runSegment code op 2 (start+39) w =
    let k := op.addWord (w route.count) (2^64-1)
    let t := put w route.count k
    if k ≠ 0 then .tail (address (start+25)) t else .tail (address (start+41)) t

def choose (op : Alu) (w : Registers) :=
  let x := op.left (w 11) 56
  put (put (put w 14 x) 14 (srai x 56)) 15 (op.plus 0 (2^64-65))

def appendSlots : List (Nat × Nat) := [(1,8), (8,0)]

structure AppendCode (code : List Insn) (start : Nat) : Prop where
  push : ∀ op w, runSegment code op 3 start w =
    let f := op.plus (w 2) (2^64-16)
    Spill.save op w f (.tail (address (start+3)) (put w 2 f)) appendSlots
  splitTag : ∀ op w, runSegment code op 4 (start+3) w =
    let t := choose op w
    if op.signedKey (t 15) < op.signedKey (t 14) then .tail (address (start+62)) t
    else .tail (address (start+7)) t
  fail : ∀ op w, runSegment code op 2 (start+65) w =
    .tail (address (start+77)) (put w 10 (op.plus 0 0))
  done : ∀ op w, runSegment code op 1 (start+76) w =
    .tail (address (start+77)) (put w 10 (op.plus 0 1))
  pop : Link.Epilogue code (start+77) 16 appendSlots

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
