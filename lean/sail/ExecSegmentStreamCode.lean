import ExecSegmentCode

/-! The stream reader takes count, list, destination in a2..a4. Its
  resident arm enters the inlined loop only when the machine points
  to a workspace with no external read callback. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch CSource.Charge

/-- Present the stream ABI in the same register order as rs_segment_list.
    Only argument registers differ, so the callers' saved words coincide. -/
def streamArgs (v : Registers) :=
  put (put (put v 12 (v 13)) 13 (v 14)) 14 (v 12)

def streamSetup (op : Alu) (w : Registers) (ptr ext : Nat) :=
  let t := put (put w 9 (op.plus (w 14) 0)) 18 (op.plus (w 13) 0)
  let t := put (put t 19 (op.plus (w 12) 0)) 8 (op.plus (w 10) 0)
  let t := put (put t 10 ptr) 10 ext
  put t 20 (op.plus (w 11) 0)

def streamPrice (op : Alu) (w : Registers) (left : Nat) :=
  let fee := op.plus (w 19) 7
  put (put (put w 10 (op.signed 32 left)) 11 fee) 11 (op.shift fee 3)

structure StreamEntry (code : List Insn) (start : Nat) : Prop where
  test : ∀ op w, runSegment code op 8 (start+10) w =
    .read 8 (op.plus (w 10) 0) fun ptr =>
    .read 8 (op.plus ptr 0) fun ext =>
      let t := streamSetup op w ptr ext
      if ext = 0 then .tail (address (start+85)) t else .tail (address (start+18)) t
  cap : ∀ op w, runSegment code op 2 (start+85) w =
    let t := put w 10 (op.plus 0 64)
    if t 10 < w 19 then .tail (address (start+136)) t else .tail (address (start+87)) t
  price : ∀ op w, runSegment code op 4 (start+87) w =
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := streamPrice op w left
      if t 10 < t 11 then .tail (address (start+136)) t else .tail (address (start+91)) t

structure StreamCode (code : List Insn) (start source : Nat) : Prop where
  push : Push code start .stream
  entry : StreamEntry code start
  loop : ∃ appendPC, WalkBatch.Preflight.Replay.LoopCode code (start+73) appendPC source .stream

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
