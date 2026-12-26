import InputDecision

/-! Instruction cuts for the initialized receipt, argument checks and
  first two witness spans. A nonempty span takes the pointer-load arm.
  The first span's size includes the one-byte witness count. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def clearTrace (op : Alu) (p : Nat) (next : Trace) : Trace :=
  .write 4 (op.plus p 16) (op.low 0) <|
  .write 4 (op.plus p 0) (op.low 0) <|
  .write 4 (op.plus p 4) (op.low 0) <|
  .write 4 (op.plus p 8) (op.low 0) <|
  .write 4 (op.plus p 12) (op.low 0) next

def countRegs (op : Alu) (w : Registers) :=
  put (put (put w 5 (op.plus (w 13) (2^64-5))) 6 (op.plus 0 (2^64-2))) 17 (op.plus 0 0)

def streamRegs (op : Alu) (w : Registers) (len : Nat) :=
  put (put (put w 17 len) 5 0x3d1000) 5 (op.plus 0x3d1000 (2^64-1792))

def partialRegs (op : Alu) (w : Registers) :=
  let t := put (put w 17 (op.plus (w 17) (w 5))) 5 0x3d1000
  put (put t 17 (op.plus (t 17) 1)) 6 (op.plus 0x3d1000 (2^64-1792))

def wireRegs (op : Alu) (w : Registers) :=
  put (put (put w 5 (op.plus (w 14) 0)) 14 0x3d1000) 14 (op.plus 0x3d1000 (2^64-1792))

structure PrefixCode (code : List Insn) (start : Nat) : Prop where
  output : ∀ op w, runSegment code op 1 start w =
    if w 16 = 0 then .tail (address (start+6)) w else .tail (address (start+1)) w
  clear : ∀ op w, runSegment code op 5 (start+1) w =
    clearTrace op (w 16) (.tail (address (start+6)) w)
  workspace : ∀ op w, runSegment code op 1 (start+6) w =
    if w 10 = 0 then .tail (address (start+100)) w else .tail (address (start+7)) w
  reset : ∀ op w, runSegment code op 3 (start+7) w =
    let t := put w 17 (op.plus (w 10) 2047)
    .write 4 (op.plus (t 17) 1021) (op.low 0) <|
    if w 11 = 0 then .tail (address (start+100)) t else .tail (address (start+10)) t
  count : ∀ op w, runSegment code op 4 (start+10) w =
    let t := countRegs op w
    if t 5 < t 6 then .tail (address (start+101)) t else .tail (address (start+14)) t
  items : ∀ op w, runSegment code op 1 (start+14) w =
    if w 12 = 0 then .tail (address (start+101)) w else .tail (address (start+15)) w
  callback : ∀ op w, runSegment code op 2 (start+15) w =
    .read 8 (op.plus (w 11) 24) fun p =>
      if p = 0 then .tail (address (start+101)) (put w 28 p)
      else .tail (address (start+17)) (put w 28 p)
  stream : ∀ op w, runSegment code op 4 (start+17) w =
    .read 8 (op.plus (w 12) 8) fun len =>
      let t := streamRegs op w len
      if t 5 < len then .tail (address (start+100)) t else .tail (address (start+21)) t
  empty : ∀ op w, runSegment code op 1 (start+21) w =
    if w 17 = 0 then .tail (address (start+24)) w else .tail (address (start+22)) w
  data : ∀ op w, runSegment code op 2 (start+22) w =
    .read 8 (op.plus (w 12) 0) fun p =>
      if p = 0 then .tail (address (start+100)) (put w 5 p)
      else .tail (address (start+24)) (put w 5 p)
  high : ∀ op w, runSegment code op 2 (start+24) w =
    let t := put w 5 (op.right (w 17) 16)
    if t 5 = 0 then .tail (address (start+28)) t else .tail (address (start+26)) t
  five : ∀ op w, runSegment code op 2 (start+26) w =
    .tail (address (start+29)) (put w 5 (op.plus 0 5))
  three : ∀ op w, runSegment code op 1 (start+28) w =
    .tail (address (start+29)) (put w 5 (op.plus 0 3))
  low : ∀ op w, runSegment code op 2 (start+29) w =
    let t := put w 6 (op.plus 0 253)
    if w 17 ≥ t 6 then .tail (address (start+32)) t else .tail (address (start+31)) t
  one : ∀ op w, runSegment code op 1 (start+31) w =
    .tail (address (start+32)) (put w 5 (op.plus 0 1))
  total : ∀ op w, runSegment code op 5 (start+32) w =
    let t := partialRegs op w
    if t 6 < t 17 then .tail (address (start+100)) t else .tail (address (start+37)) t
  decoded : ∀ op w, runSegment code op 2 (start+37) w =
    .read 8 (op.plus (w 12) 24) fun n =>
      if w 6 < n then .tail (address (start+100)) (put w 5 n)
      else .tail (address (start+39)) (put w 5 n)
  zero : ∀ op w, runSegment code op 1 (start+39) w =
    if w 5 = 0 then .tail (address (start+42)) w else .tail (address (start+40)) w
  pointer : ∀ op w, runSegment code op 2 (start+40) w =
    .read 8 (op.plus (w 12) 16) fun p =>
      if p = 0 then .tail (address (start+100)) (put w 6 p)
      else .tail (address (start+42)) (put w 6 p)
  pool : ∀ op w, runSegment code op 1 (start+42) w =
    if w 15 = 0 then .tail (address (start+44)) w else .tail (address (start+43)) w
  wire : ∀ op w, runSegment code op 4 (start+43) w =
    let t := wireRegs op w
    if t 14 < t 5 then .tail (address (start+100)) t else .tail (address (start+47)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
