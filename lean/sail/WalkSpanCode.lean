import WalkSpanTake

/-! Locate the reader setup and both rs_take calls in run_deque_program.
  Addresses here are relative to the same routine loop as preflight. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v w t u r : Registers} {site start fuel slot d p addr origin : Nat}
  {m a z : RAM} {wire : List UInt8} {s : Cpu}
  {dir : ReleaseControl.Directory} {bytes text : List Nat}
  {i j n position : Nat} {peak : RoutineDepth.Frames} {body : Nat × List UInt8}
  {rows : List (Nat × List UInt8)} {defs : List ReleaseControl.Routine}
variable {program : List UInt8} {cost size key value : Nat}
variable {take pos len dest back : Nat}

def readerOffset (op : Alu) := op.plus 8192 1872

def mainSpanArgs (op : Alu) (w : Registers) (pos : Nat) :=
  let t := put (put w 10 pos) 11 (op.minus (w 9) pos)
  let t := put (put t 10 8192) 10 (readerOffset op)
  put (put t 10 (op.plus (w 2) (readerOffset op))) 12 (op.plus (w 2) 8)

def routineSpanArgs (op : Alu) (w : Registers) :=
  let t := put (put w 10 8192) 10 (readerOffset op)
  put (put t 10 (op.plus (w 2) (readerOffset op))) 12 (op.plus (w 18) 0)

structure MainSpan (code : List Insn) (site take : Nat) : Prop where
  room : 40 ≤ site
  setup : ∀ op w, runSegment code op 8 (site-40) w =
    .read 8 (op.plus (w 20) 352) fun pos =>
      runSegment code op 2 (site-34) (mainSpanArgs op w pos)
  call : Replay.callTarget code (site-34) = some (address take)
  check : ∀ w, runSegment code rv 1 (site-32) w =
    if w 10 = 0 then .tail (address (site+136)) w else .tail (address (site-31)) w

def rangeInit (op : Alu) (w : Registers) :=
  let slot := op.plus (w 2) 24
  let minusOne := op.plus 0 (2^64-1)
  put (put (put (put w 21 slot) 10 minusOne) 22 (op.right minusOne 32)) 18 slot

def previousRow (op : Alu) (w : Registers) :=
  let wide := op.left (w 22) 32
  let offset := op.right wide 27
  put (put (put w 10 wide) 10 offset) 10 (op.plus (w 21) offset)

def incrementRow (op : Alu) (w : Registers) :=
  put (put (put w 22 (op.plus (w 22) 1)) 19 (op.plus (w 19) (2^64-1))) 18
    (op.plus (w 18) 32)

structure BodySpans (code : List Insn) (site take : Nat) : Prop where
  room : 66 ≤ site
  init : ∀ op w, runSegment code op 5 (site-66) w =
    .tail (address (site-50)) (rangeInit op w)
  read : ∀ op w, runSegment code op 2 (site-50) w =
    .read 8 (op.plus (w 18) 8) fun size =>
    if size = 0 then .tail (address (site-61)) (put w 11 size)
    else .tail (address (site-48)) (put w 11 size)
  setup : ∀ op w, runSegment code op 6 (site-48) w =
    runSegment code op 2 (site-44) (routineSpanArgs op w)
  call : Replay.callTarget code (site-44) = some (address take)
  check : ∀ w, runSegment code rv 1 (site-42) w =
    if w 10 ≠ 0 then .tail (address (site-54)) w else .tail (address (site-41)) w
  fail : ∀ w, runSegment code rv 1 (site-41) w = .tail (address (site+136)) w
  inheritBody : ∀ op w, runSegment code op 7 (site-61) w =
    let t := previousRow op w
    .read 8 (op.plus (t 10) 8) fun len =>
    .write 8 (op.plus (w 18) 8) len <|
    .read 8 (op.plus (t 10) 0) fun p =>
    .write 8 (op.plus (w 18) 0) p <|
    .tail (address (site-54)) (put (put t 11 len) 10 p)
  next : ∀ op w, runSegment code op 4 (site-54) w =
    let t := incrementRow op w
    if t 19 = 0 then .tail (address (site-40)) t else .tail (address (site-50)) t

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
