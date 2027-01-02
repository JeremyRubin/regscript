import SourceImmediate
import WalkIfScan

/-! Execution mode of the inlined IF handler. Fetch a source, check its width
  and OR the nonzero tests over all bytes before saving the slot.
  Zero selectors bypass the value loads. -/
namespace RegScript.RV64.SailProof.WalkBatch.Conditional

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def sourceRegs (op : Alu) (w : Registers) (b : Nat) :=
  let t := put (put w 8 b) 12 (op.plus (w 2) 24)
  put (put t 10 (op.plus (w 18) 0)) 11 (op.plus b 0)

def widthRegs (op : Alu) (w : Registers) (n : Nat) :=
  let t := put (put w 10 (op.plus (w 8) (2^64-64))) 11 n
  put (put t 10 (op.mask (t 10) 255)) 12 (op.plus 0 206)

def testRegs (op : Alu) (w : Registers) (b : Nat) :=
  let t := put (put w 13 b) 12 (op.plus (w 12) 1)
  let t := put t 13 (op.ltU 0 b)
  put t 10 (op.join (t 10) (t 13))

structure TruthCode (code : List Insn) (start source : Nat) : Prop where
  setup : ∀ op w, runSegment code op 6 (start+632) w =
    .read 1 (op.plus (w 2) 55) fun sel =>
      runSegment code op 2 (start+636) (sourceRegs op w sel)
  call : Replay.callTarget code (start+636) = some (address source)
  room : address (start+638) < 2^64
  success : ∀ w, runSegment code rv 1 (start+638) w =
    if w 10 = 0 then .tail (address (start+65)) w else .tail (address (start+639)) w
  width : ∀ op w, runSegment code op 5 (start+639) w =
    .read 8 (op.plus (w 2) 32) fun n =>
      let t := widthRegs op w n
      if t 12 < t 10 then .tail (address (start+646)) t else .tail (address (start+644)) t
  eight : ∀ w, runSegment code rv 2 (start+644) w =
    if w 11 ≠ 8 then .tail (address (start+65)) (put w 10 8)
    else .tail (address (start+646)) (put w 10 8)
  zero : ∀ op w, runSegment code op 3 (start+646) w =
    let t := put (put w 10 (op.mask (w 8) 240)) 12 (op.plus 0 32)
    if t 10 = t 12 then .tail (address (start+689)) t else .tail (address (start+649)) t
  empty : ∀ w, runSegment code rv 1 (start+649) w =
    if w 11 = 0 then .tail (address (start+689)) w else .tail (address (start+650)) w
  init : ∀ op w, runSegment code op 3 (start+650) w =
    .read 8 (op.plus (w 2) 24) fun p =>
      .tail (address (start+653)) (put (put (put w 10 (op.plus 0 0)) 12 p) 11 (op.plus p (w 11)))
  byte : ∀ op w, runSegment code op 5 (start+653) w =
    .read 1 (op.plus (w 12) 0) fun b =>
      let t := testRegs op w b
      if t 12 ≠ w 11 then .tail (address (start+653)) t else .tail (address (start+658)) t
  decision : ∀ op w, runSegment code op 6 (start+658) w =
    .read 8 (op.plus (w 9) 8) fun len =>
      let t := put (put w 11 len) 10 (op.mask (w 10) 1)
      .write 4 (op.plus (w 21) 24) (op.low len) <|
      .write 4 (op.plus (w 21) 28) (op.low (w 20)) <|
      .write 4 (op.plus (w 21) 32) (op.low 0) <|
        if t 10 = 0 then .tail (address (start+693)) t else .tail (address (start+664)) t
  left : ∀ w, runSegment code rv 1 (start+664) w =
    .tail (address (start+317)) w
  skip : ∀ op w, runSegment code op 4 (start+689) w =
    .read 8 (op.plus (w 9) 8) fun len =>
      .write 4 (op.plus (w 21) 24) (op.low len) <|
      .write 4 (op.plus (w 21) 28) (op.low (w 20)) <|
      .write 4 (op.plus (w 21) 32) (op.low 0) <|
        .tail (address (start+693)) (put w 10 len)
  right : ∀ op w, runSegment code op 5 (start+693) w =
    let x := op.right (op.plus 0 (2^64-1)) 32
    .write 8 (op.plus (w 9) 16) (w 19) <|
      .tail (address (start+317)) (put (put (put w 10 (op.plus 0 (2^64-1))) 10 x) 19 (op.mask (w 20) x))


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional
