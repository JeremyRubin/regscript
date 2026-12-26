import CellWriteMask
import Link.Move
import RegScript.RV.Transfer

/-! Linked shadow-storage path of write_cell. Zero-length values
  skip memmove but still set the length and dirty bit. -/
namespace RegScript.RV64.SailProof.CellWrite

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc p n d fuel cell index workspace slot ptr width shadow : Nat}
  {mask machine : Nat}

def shadowAddr (op : Alu) (w : Registers) :=
  let t := put (put w 11 (op.left (w 9) 3)) 13 (op.left (w 9) 9)
  let t := put t 11 (op.plus (t 13) (t 11))
  let t := put t 11 (op.plus (t 19) (t 11))
  put t 11 (op.plus (t 11) 30)

def moveArgs (op : Alu) (w : Registers) :=
  put (put (put w 10 (op.plus (w 11) 0)) 11 (op.plus (w 12) 0)) 12 (op.plus (w 8) 0)

def shadowArgs (op : Alu) (w : Registers) :=
  moveArgs op (put w 20 (op.plus (w 10) 0))

def lengthRegs (op : Alu) (w : Registers) (source : Nat) :=
  let t := put w 9 (op.left (w 9) 1)
  put t 9 (op.plus source (t 9))

def marked (op : Alu) (w : Registers) (dirty : Nat) :=
  let t := put w 10 (op.signed 16 dirty)
  put t 10 (op.join (t 10) (t 18))

structure ShadowCode (code : List Insn) (cell : Nat) : Prop where
  load : ∀ op w, runSegment code op 2 (cell+17) w =
    .read 8 (op.plus (w 13) 1864) fun shadow =>
      let t := put w 19 shadow
      if w 8 = 0 then .tail (address (cell+31)) t else .tail (address (cell+19)) t
  addressOf : ∀ op w, runSegment code op 5 (cell+19) w =
    .tail (address (cell+24)) (shadowAddr op w)
  setup : ∀ op w, runSegment code op 6 (cell+24) w =
    runSegment code op 2 (cell+28) (shadowArgs op w)
  target : Replay.callTarget code (cell+28) = some (address 49154)
  reload : ∀ op w, runSegment code op 1 (cell+30) w =
    .read 8 (op.plus (w 20) 344) fun d =>
      .tail (address (cell+31)) (put w 13 d)
  length : ∀ op w, runSegment code op 3 (cell+31) w =
    let t := lengthRegs op w (w 19)
    .write 2 (op.plus (t 9) 0) (op.half (w 8)) (.tail (address (cell+34)) t)
  dirty : ∀ op w, runSegment code op 4 (cell+34) w =
    .read 2 (op.plus (w 13) 1874) fun dirty =>
      let t := marked op w dirty
      .write 2 (op.plus (w 13) 1874) (op.half (t 10)) (.tail (address (cell+69)) t)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.CellWrite
