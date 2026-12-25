import SourceImmediate
import WalkIfScan

/-! Execution-mode enter_branch. Fetch a source, check its width
  and OR the nonzero tests over all bytes before saving the slot.
  Zero selectors bypass the value loads. -/
namespace RegScript.RV64.SailProof.WalkBatch.Conditional

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def sourceRegs (op : Alu) (w : Registers) :=
  let t := put (put w 20 (op.plus (w 12) 0)) 12 (op.plus (w 2) 8)
  let t := put (put t 19 (op.plus (w 10) 0)) 21 (op.plus (w 11) 0)
  put (put t 18 (op.plus (w 13) 0)) 11 (op.plus (w 13) 0)

def readerRegs (op : Alu) (w : Registers) :=
  put (put w 12 (op.plus (w 20) 0)) 11 (op.plus (w 21) 0)

def widthRegs (op : Alu) (w : Registers) (n : Nat) :=
  let t := put (put w 10 (op.plus (w 18) (2^64-64))) 13 n
  put (put t 10 (op.mask (t 10) 255)) 14 (op.plus 0 206)

def testRegs (op : Alu) (w : Registers) (b : Nat) :=
  let t := put (put w 15 b) 14 (op.plus (w 14) 1)
  let t := put t 15 (op.ltU 0 b)
  put t 10 (op.join (t 10) (t 15))

structure TruthCode (code : List Insn) (start source : Nat) : Prop where
  setup : ∀ op w, runSegment code op 8 (start+620) w =
    runSegment code op 2 (start+626) (sourceRegs op w)
  call : Replay.callTarget code (start+626) = some (address source)
  room : address (start+628) < 2^64
  success : ∀ w, runSegment code rv 1 (start+628) w =
    if w 10 = 0 then .tail (address (start+602)) w else .tail (address (start+629)) w
  deque : ∀ op w, runSegment code op 4 (start+629) w =
    .read 8 (op.plus (w 19) 352) fun pool =>
      let t := put (readerRegs op w) 10 pool
      if pool = 0 then .tail (address (start+659)) t else .tail (address (start+633)) t
  width : ∀ op w, runSegment code op 5 (start+633) w =
    .read 8 (op.plus (w 2) 16) fun n =>
      let t := widthRegs op w n
      if t 14 < t 10 then .tail (address (start+640)) t else .tail (address (start+638)) t
  eight : ∀ w, runSegment code rv 2 (start+638) w =
    if w 13 ≠ 8 then .tail (address (start+602)) (put w 10 8)
    else .tail (address (start+640)) (put w 10 8)
  zero : ∀ op w, runSegment code op 3 (start+640) w =
    let t := put (put w 10 (op.mask (w 18) 240)) 14 (op.plus 0 32)
    if t 10 = t 14 then .tail (address (start+670)) t else .tail (address (start+643)) t
  empty : ∀ w, runSegment code rv 1 (start+643) w =
    if w 13 = 0 then .tail (address (start+670)) w else .tail (address (start+644)) w
  init : ∀ op w, runSegment code op 3 (start+644) w =
    .read 8 (op.plus (w 2) 8) fun p =>
      .tail (address (start+647)) (put (put (put w 10 (op.plus 0 0)) 14 p) 13 (op.plus p (w 13)))
  byte : ∀ op w, runSegment code op 5 (start+647) w =
    .read 1 (op.plus (w 14) 0) fun b =>
      let t := testRegs op w b
      if t 14 ≠ w 13 then .tail (address (start+647)) t else .tail (address (start+652)) t
  decision : ∀ op w, runSegment code op 6 (start+652) w =
    .read 8 (op.plus (w 11) 8) fun len =>
      let t := put (put w 13 len) 10 (op.mask (w 10) 1)
      .write 4 (op.plus (w 12) 0) (op.low len) <|
      .write 4 (op.plus (w 12) 4) (op.low (w 9)) <|
      .write 4 (op.plus (w 12) 8) (op.low 0) <|
        if t 10 ≠ 0 then .tail (address (start+609)) t else .tail (address (start+658)) t
  jump : ∀ w, runSegment code rv 1 (start+658) w = .tail (address (start+674)) w
  skip : ∀ op w, runSegment code op 4 (start+670) w =
    .read 8 (op.plus (w 11) 8) fun len =>
      .write 4 (op.plus (w 12) 4) (op.low (w 9)) <|
      .write 4 (op.plus (w 12) 0) (op.low len) <|
      .write 4 (op.plus (w 12) 8) (op.low 0) <|
        .tail (address (start+674)) (put w 10 len)
  right : ∀ op w, runSegment code op 5 (start+674) w =
    let t := put (put w 10 (op.plus 0 (2^64-1))) 10 (op.right (op.plus 0 (2^64-1)) 32)
    (.write 8 (op.plus (w 11) 16) (w 8) <|
      .tail (address (start+609)) (put t 8 (op.mask (t 9) (t 10))))
  finish : ∀ op w, runSegment code op 2 (start+609) w =
    (.write 8 (op.plus (w 11) 8) (w 8) <|
      .tail (address (start+611)) (put w 10 (op.plus 0 1)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional
