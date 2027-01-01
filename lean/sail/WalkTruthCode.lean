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
  let t := put (put w 8 b) 12 (op.plus (w 2) 40)
  put (put t 10 (op.plus (w 18) 0)) 11 (op.plus b 0)

def widthRegs (op : Alu) (w : Registers) (n : Nat) :=
  let t := put (put w 10 (op.plus (w 8) (2^64-64))) 11 n
  put (put t 10 (op.mask (t 10) 255)) 12 (op.plus 0 206)

def testRegs (op : Alu) (w : Registers) (b : Nat) :=
  let t := put (put w 13 b) 12 (op.plus (w 12) 1)
  let t := put t 13 (op.ltU 0 b)
  put t 10 (op.join (t 10) (t 13))

structure TruthCode (code : List Insn) (start source : Nat) : Prop where
  save : ∀ op w, runSegment code op 2 (start+494) w =
    (.write 8 (op.plus (w 2) 0) (w 14) <|
    .write 8 (op.plus (w 2) 8) (w 12) <|
      .tail (address (start+496)) w)
  setup : ∀ op w, runSegment code op 6 (start+496) w =
    .read 1 (op.plus (w 2) 39) fun sel =>
      runSegment code op 2 (start+500) (sourceRegs op w sel)
  call : Replay.callTarget code (start+500) = some (address source)
  room : address (start+502) < 2^64
  success : ∀ w, runSegment code rv 1 (start+502) w =
    if w 10 = 0 then .tail (address (start+63)) w else .tail (address (start+503)) w
  width : ∀ op w, runSegment code op 5 (start+503) w =
    .read 8 (op.plus (w 2) 48) fun n =>
      let t := widthRegs op w n
      if t 12 < t 10 then .tail (address (start+510)) t else .tail (address (start+508)) t
  eight : ∀ w, runSegment code rv 2 (start+508) w =
    if w 11 ≠ 8 then .tail (address (start+63)) (put w 10 8)
    else .tail (address (start+510)) (put w 10 8)
  zero : ∀ op w, runSegment code op 3 (start+510) w =
    let t := put (put w 10 (op.mask (w 8) 240)) 12 (op.plus 0 32)
    if t 10 = t 12 then .tail (address (start+542)) t else .tail (address (start+513)) t
  empty : ∀ w, runSegment code rv 1 (start+513) w =
    if w 11 = 0 then .tail (address (start+542)) w else .tail (address (start+514)) w
  init : ∀ op w, runSegment code op 3 (start+514) w =
    .read 8 (op.plus (w 2) 40) fun p =>
      .tail (address (start+517)) (put (put (put w 10 (op.plus 0 0)) 12 p) 11 (op.plus p (w 11)))
  byte : ∀ op w, runSegment code op 5 (start+517) w =
    .read 1 (op.plus (w 12) 0) fun b =>
      let t := testRegs op w b
      if t 12 ≠ w 11 then .tail (address (start+517)) t else .tail (address (start+522)) t
  decision : ∀ op w, runSegment code op 8 (start+522) w =
    .read 8 (op.plus (w 9) 8) fun len =>
    .read 8 (op.plus (w 2) 0) fun slot =>
    .write 4 (op.plus slot 24) (op.low len) <|
    .read 8 (op.plus (w 2) 8) fun stop =>
      let t := put (put (put (put w 11 len) 12 (op.mask (w 10) 1)) 13 slot) 10 stop
      .write 4 (op.plus slot 28) (op.low stop) <|
      .write 4 (op.plus slot 32) (op.low 0) <|
        if t 12 = 0 then .tail (address (start+548)) t else .tail (address (start+530)) t
  left : ∀ op w, runSegment code op 2 (start+530) w =
    .tail (address (start+233)) (put w 10 (op.plus (w 9) 0))
  skip : ∀ op w, runSegment code op 6 (start+542) w =
    .read 8 (op.plus (w 9) 8) fun len =>
    .read 8 (op.plus (w 2) 0) fun slot =>
    .write 4 (op.plus slot 24) (op.low len) <|
    .read 8 (op.plus (w 2) 8) fun stop =>
    .write 4 (op.plus slot 28) (op.low stop) <|
    .write 4 (op.plus slot 32) (op.low 0) <|
      .tail (address (start+548)) (put (put (put w 10 len) 11 slot) 10 stop)
  right : ∀ op w, runSegment code op 7 (start+548) w =
    (.write 8 (op.plus (w 9) 16) (w 19) <|
    .read 8 (op.plus (w 2) 8) fun stop =>
      let x := op.plus 0 (2^64-1)
      let t := put (put w 10 x) 12 (op.right x 32)
      let t := put (put t 10 (op.plus (w 9) 0)) 11 stop
      .tail (address (start+233)) (put t 19 (op.mask stop (t 12))))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional
