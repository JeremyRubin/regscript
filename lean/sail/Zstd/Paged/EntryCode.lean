import ZstdPC
import Link.Epilogue
import Link.Fill
import Link.Spills
import RegScript.RV.Transfer

/-! Instruction boundaries of the visitor and lifetime planner. Both
    wrappers build the same 184-byte Output record before calling decode. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def visitSlots : List (Nat × Nat) :=
  [(1,248),(8,240),(9,232),(18,224),(19,216),(20,208),(21,200),(22,192)]

def planSlots : List (Nat × Nat) :=
  [(1,232),(8,224),(9,216),(18,208),(19,200),(20,192),(21,184)]

def biased (op : Alu) (n : Nat) :=
  op.plus n (op.plus (sx 32 (0xffc2f*4096)) 0x6ff)

def threshold (op : Alu) := op.plus (sx 32 (0xffc4f*4096)) 0x700

def capRegs (op : Alu) (v : Registers) (size out : Nat) :=
  let n := op.plus (v 14) 0
  let w := put (put v size n) out (op.plus (v 13) 0)
  let t := put (put w 13 (sx 32 (0xffc2f*4096))) 14 (sx 32 (0xffc4f*4096))
  let a := put t 13 (op.plus (sx 32 (0xffc2f*4096)) 0x6ff)
  put (put a 13 (biased op n)) 14 (threshold op)

def visitClear (op : Alu) (v : Registers) :=
  let dst := op.plus (v 2) 16
  let w := put (put (put v 8 (op.plus (v 16) 0)) 9 (op.plus (v 15) 0)) 13 dst
  let t := put (put (put w 20 (op.plus (v 12) 0)) 12 (op.plus 0 176)) 21 (op.plus (v 10) 0)
  put (put (put t 10 (op.plus dst 0)) 22 (op.plus (v 11) 0)) 11 (op.plus 0 0)

def callRegs (op : Alu) (v : Registers) (off work src count : Nat) :=
  put (put (put (put v 13 (op.plus (v 2) off)) 10 (op.plus (v work) 0))
    11 (op.plus (v src) 0)) 12 (op.plus (v count) 0)

structure VisitCode (code : List Insn) (start : Nat) : Prop where
  enter : ∀ op v, runSegment code op 17 start v =
    let sp := op.plus (v 2) (2^64-256)
    let t := capRegs op (put v 2 sp) 18 19
    Spill.save op v sp (if t 13 ≥ t 14 then .tail (address (start+19)) t
      else .tail (address (start+17)) t) visitSlots
  reject : ∀ op w, runSegment code op 2 (start+17) w =
    .tail (address (start+40)) (put w 10 (op.plus 0 0))
  prepare : ∀ op w, runSegment code op 9 (start+19) w =
    .tail (address (start+28)) (visitClear op w)
  clear : Replay.callTarget code (start+28) = some (address 49153)
  init : ∀ op w, runSegment code op 8 (start+30) w =
    (.write 8 (op.plus (w 2) 8) (w 19) <|
    .write 4 (op.plus (w 2) 20) (op.low (w 18)) <|
    .write 8 (op.plus (w 2) 168) (w 9) <|
    .write 8 (op.plus (w 2) 176) (w 8) <|
    .tail (address (start+38)) (callRegs op w 8 21 22 20))
  call : Replay.callTarget code (start+38) = some (address ZstdPC.decode)
  pop : Link.Epilogue code (start+40) 256 visitSlots

def planRegs (op : Alu) (v : Registers) (sp : Nat) :=
  put (put (put v 2 sp) 19 (op.plus (v 10) 0)) 10 (op.plus 0 0)

def planClear (op : Alu) (v : Registers) :=
  let w := put (put (put v 8 (op.plus (v 15) 0)) 18 (op.plus (v 11) 0)) 9 (op.plus (v 12) 0)
  put (put (put w 10 (op.plus (v 2) 8)) 12 (op.plus 0 168)) 11 (op.plus 0 0)

def indexRegs (op : Alu) (w : Registers) :=
  let n := op.plus (w 20) 2047
  put (put (put w 10 (op.plus 0 0)) 11 n) 11 (op.right n 11)

structure PlanCode (code : List Insn) (start : Nat) : Prop where
  enter : ∀ op v, runSegment code op 11 start v =
    let sp := op.plus (v 2) (2^64-240)
    let t := planRegs op v sp
    Spill.save op v sp (if v 15 = 0 then .tail (address (start+43)) t
      else .tail (address (start+11)) t) planSlots
  size : ∀ op w, runSegment code op 8 (start+11) w =
    let t := capRegs op w 20 21
    if t 13 < t 14 then .tail (address (start+43)) t else .tail (address (start+19)) t
  prepare : ∀ op w, runSegment code op 6 (start+19) w =
    .tail (address (start+25)) (planClear op w)
  clear : Replay.callTarget code (start+25) = some (address 49153)
  init : ∀ op w, runSegment code op 6 (start+27) w =
    (.write 8 (op.plus (w 2) 0) (w 21) <|
    .write 4 (op.plus (w 2) 12) (op.low (w 20)) <|
    .write 8 (op.plus (w 2) 176) (w 8) <|
    .tail (address (start+33)) (indexRegs op w))
  step : ∀ op w, runSegment code op 4 (start+33) w =
    let next := op.plus (w 10) 1
    let t := put (put w 10 next) 8 (op.plus (w 8) 2)
    .write 2 (op.plus (w 8) 0) (op.half (w 10)) <|
    if w 11 ≠ next then .tail (address (start+33)) t else .tail (address (start+37)) t
  ready : ∀ op w, runSegment code op 4 (start+37) w =
    .tail (address (start+41)) (callRegs op w 0 19 18 9)
  call : Replay.callTarget code (start+41) = some (address ZstdPC.decode)
  pop : Link.Epilogue code (start+43) 240 planSlots

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
