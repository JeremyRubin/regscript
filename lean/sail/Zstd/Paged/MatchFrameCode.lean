import Link.Epilogue
import Link.Spills

/-! The match helper saves every callee-saved register. It checks
    the P2 window and the available output before checking length. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

def slots : List (Nat × Nat) :=
  [(1,104),(8,96),(9,88),(18,80),(19,72),(20,64),(21,56),(22,48),
    (23,40),(24,32),(25,24),(26,16),(27,8)]

def checkRegs (op : Alu) (w : Registers) :=
  let t := put (put w 9 (op.plus (w 11) 0)) 18 (op.plus (w 10) 0)
  put (put t 10 16384) 19 (op.plus 0 0)

def beginRegs (op : Alu) (w : Registers) :=
  let t := put (put (put w 27 (op.plus 0 1)) 23 (op.plus 0 3)) 24 (op.plus 0 62)
  put t 27 (op.left (t 27) 11)

structure FrameCode (code : List Insn) (start : Nat) : Prop where
  enter : ∀ op w, runSegment code op 15 start w =
    let sp := op.plus (w 2) (2^64-112)
    let r := put w 2 sp
    Spill.save op w sp
      (if w 11 = 0 then .tail (address (start+204)) r
       else .tail (address (start+15)) r) slots
  limit : ∀ op w, runSegment code op 5 (start+15) w =
    let r := checkRegs op w
    if 16384 < w 11 then .tail (address (start+207)) r
    else .tail (address (start+20)) r
  prior : ∀ op w, runSegment code op 2 (start+20) w =
    .read 4 (op.plus (w 18) 8) fun p =>
      let r := put w 10 (op.signed 32 p)
      if r 10 < w 9 then .tail (address (start+207)) r
      else .tail (address (start+22)) r
  length : ∀ op w, runSegment code op 2 (start+22) w =
    let r := put w 26 (op.plus (w 12) 0)
    if w 12 = 0 then .tail (address (start+206)) r
    else .tail (address (start+24)) r
  beginRun : ∀ op w, runSegment code op 5 (start+24) w =
    .tail (address (start+40)) (beginRegs op w)
  zero : ∀ op w, runSegment code op 2 (start+204) w =
    .tail (address (start+207)) (put w 19 (op.plus 0 0))
  empty : ∀ op w, runSegment code op 1 (start+206) w =
    .tail (address (start+207)) (put w 19 (op.plus 0 1))
  status : ∀ op w, runSegment code op 1 (start+207) w =
    .tail (address (start+208)) (put w 10 (op.plus (w 19) 0))
  pop : Link.Epilogue code (start+208) 112 slots

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
