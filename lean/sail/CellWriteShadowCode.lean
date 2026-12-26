import CellWriteMask
import Link.Move
import RegScript.RV.Transfer

/-! Linked shadow-storage path of rs_write_value. Zero-length values
  skip memmove but still set the length and dirty bit. -/
namespace RegScript.RV64.SailProof.CellWrite

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc p n d fuel cell index workspace slot ptr width shadow : Nat}
  {mask machine : Nat}

def shadowAddr (op : Alu) (w : Registers) :=
  let t := put (put w 14 (op.left (w 11) 3)) 15 (op.left (w 11) 9)
  let t := put t 14 (op.plus (t 15) (t 14))
  let t := put t 14 (op.plus (t 9) (t 14))
  put t 14 (op.plus (t 14) 30)

def moveArgs (op : Alu) (w : Registers) (reg len : Nat) :=
  let t := put w 10 (op.plus (w 14) 0)
  let t := put t reg (op.plus (w 11) 0)
  let t := put t 11 (op.plus (w 12) 0)
  let t := put t 12 (op.plus (w 13) 0)
  put t len (op.plus (w 13) 0)

def shadowArgs (op : Alu) (w : Registers) :=
  moveArgs op (put w 20 (op.plus (w 10) 0)) 18 19

def resumeArgs (op : Alu) (w : Registers) (reg len : Nat) :=
  put (put w 11 (op.plus (w reg) 0)) 13 (op.plus (w len) 0)

def lengthRegs (op : Alu) (w : Registers) (source : Nat) :=
  let t := put w 11 (op.left (w 11) 1)
  put t 11 (op.plus source (t 11))

def marked (op : Alu) (w : Registers) (dirty : Nat) :=
  let t := put w 10 (op.signed 16 dirty)
  put t 10 (op.join (t 10) (t 8))

structure ShadowCode (code : List Insn) (cell : Nat) : Prop where
  load : ∀ op w, runSegment code op 2 (cell+13) w =
    .read 8 (op.plus (w 14) 1864) fun shadow =>
      let t := put w 9 shadow
      if w 13 = 0 then .tail (address (cell+31)) t else .tail (address (cell+15)) t
  addressOf : ∀ op w, runSegment code op 5 (cell+15) w =
    .tail (address (cell+20)) (shadowAddr op w)
  setup : ∀ op w, runSegment code op 8 (cell+20) w =
    runSegment code op 2 (cell+26) (shadowArgs op w)
  target : Replay.callTarget code (cell+26) = some (address 49154)
  reload : ∀ op w, runSegment code op 3 (cell+28) w =
    .read 8 (op.plus (w 20) 344) fun d =>
      .tail (address (cell+31)) (put (resumeArgs op w 18 19) 14 d)
  length : ∀ op w, runSegment code op 3 (cell+31) w =
    let t := lengthRegs op w (w 9)
    .write 2 (op.plus (t 11) 0) (op.half (w 13)) (.tail (address (cell+34)) t)
  dirty : ∀ op w, runSegment code op 4 (cell+34) w =
    .read 2 (op.plus (w 14) 1874) fun dirty =>
      let t := marked op w dirty
      .write 2 (op.plus (w 14) 1874) (op.half (t 10)) (.tail (address (cell+72)) t)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.CellWrite
