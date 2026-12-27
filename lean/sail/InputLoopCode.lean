import InputDecision

/-! The remaining witness descriptors are the control span and an
  optional annex. The loop skips the data pointer for an empty span.
  Each turn adds the payload length and the CompactSize width. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {v w t caller : Registers} {base start fuel addr n physical left : Nat}

def loopSetup (op : Alu) (w : Registers) :=
  let t := put (put w 17 (op.plus (w 13) (2^64-2))) 5 (op.plus (w 12) 40)
  put (put t 6 (op.plus 0 253)) 7 (op.plus (w 7) (2^64-1791))

def loopSum (op : Alu) (w : Registers) :=
  let t := put w 29 (op.plus (w 30) (w 29))
  put t 29 (op.plus (t 29) (w 31))

def loopAdvance (op : Alu) (w : Registers) :=
  put (put w 17 (op.plus (w 17) (2^64-1))) 5 (op.plus (w 5) 16)

structure LoopCode (code : List Insn) (start : Nat) : Prop where
  setup : ∀ op w, runSegment code op 4 (start+63) w =
    .tail (address (start+67)) (loopSetup op w)
  length : ∀ op w, runSegment code op 2 (start+67) w =
    .read 8 (op.plus (w 5) 0) fun n =>
      let t := put w 30 n
      if w 14 < n then .tail (address (start+193)) t else .tail (address (start+69)) t
  empty : ∀ op w, runSegment code op 1 (start+69) w =
    if w 30 = 0 then .tail (address (start+72)) w else .tail (address (start+70)) w
  data : ∀ op w, runSegment code op 2 (start+70) w =
    .read 8 (op.plus (w 5) (2^64-8)) fun p =>
      let t := put w 31 p
      if p = 0 then .tail (address (start+193)) t else .tail (address (start+72)) t
  high : ∀ op w, runSegment code op 2 (start+72) w =
    let t := put w 31 (op.right (w 30) 16)
    if t 31 = 0 then .tail (address (start+76)) t else .tail (address (start+74)) t
  five : ∀ op w, runSegment code op 2 (start+74) w =
    .tail (address (start+77)) (put w 31 (op.plus 0 5))
  setThree : ∀ op w, runSegment code op 1 (start+76) w =
    .tail (address (start+77)) (put w 31 (op.plus 0 3))
  low : ∀ op w, runSegment code op 1 (start+77) w =
    if w 30 ≥ w 6 then .tail (address (start+79)) w else .tail (address (start+78)) w
  one : ∀ op w, runSegment code op 1 (start+78) w =
    .tail (address (start+79)) (put w 31 (op.plus 0 1))
  total : ∀ op w, runSegment code op 3 (start+79) w =
    let t := loopSum op w
    if t 29 ≥ w 7 then .tail (address (start+193)) t else .tail (address (start+82)) t
  next : ∀ op w, runSegment code op 3 (start+82) w =
    let t := loopAdvance op w
    if t 17 ≠ 0 then .tail (address (start+67)) t else .tail (address (start+85)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
