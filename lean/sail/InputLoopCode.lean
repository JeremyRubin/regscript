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
  let t := put w 29 (op.plus (w 29) (w 8))
  put t 8 (op.plus (t 29) (w 30))

def loopAdvance (op : Alu) (w : Registers) :=
  put (put w 17 (op.plus (w 17) (2^64-1))) 5 (op.plus (w 5) 16)

structure LoopCode (code : List Insn) (start : Nat) : Prop where
  setup : ∀ op w, runSegment code op 4 (start+71) w =
    .tail (address (start+75)) (loopSetup op w)
  length : ∀ op w, runSegment code op 2 (start+75) w =
    .read 8 (op.plus (w 5) 0) fun n =>
      let t := put w 29 n
      if w 14 < n then .tail (address (start+261)) t else .tail (address (start+77)) t
  empty : ∀ op w, runSegment code op 1 (start+77) w =
    if w 29 = 0 then .tail (address (start+80)) w else .tail (address (start+78)) w
  data : ∀ op w, runSegment code op 2 (start+78) w =
    .read 8 (op.plus (w 5) (2^64-8)) fun p =>
      let t := put w 30 p
      if p = 0 then .tail (address (start+261)) t else .tail (address (start+80)) t
  high : ∀ op w, runSegment code op 2 (start+80) w =
    let t := put w 30 (op.right (w 29) 16)
    if t 30 = 0 then .tail (address (start+84)) t else .tail (address (start+82)) t
  five : ∀ op w, runSegment code op 2 (start+82) w =
    .tail (address (start+85)) (put w 30 (op.plus 0 5))
  setThree : ∀ op w, runSegment code op 1 (start+84) w =
    .tail (address (start+85)) (put w 30 (op.plus 0 3))
  low : ∀ op w, runSegment code op 1 (start+85) w =
    if w 29 ≥ w 6 then .tail (address (start+87)) w else .tail (address (start+86)) w
  one : ∀ op w, runSegment code op 1 (start+86) w =
    .tail (address (start+87)) (put w 30 (op.plus 0 1))
  total : ∀ op w, runSegment code op 3 (start+87) w =
    let t := loopSum op w
    if t 8 ≥ w 7 then .tail (address (start+261)) t else .tail (address (start+90)) t
  next : ∀ op w, runSegment code op 3 (start+90) w =
    let t := loopAdvance op w
    if t 17 ≠ 0 then .tail (address (start+75)) t else .tail (address (start+93)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
