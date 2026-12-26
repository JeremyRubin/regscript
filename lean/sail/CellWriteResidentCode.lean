import CellWriteShadowRun

/-! Workspace branch of rs_write_value, including the indirect store for
  values wider than the resident payload. Register indices skip the
  overflow lookup regardless of the stack capacity. -/
namespace RegScript.RV64.SailProof.CellWrite

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc p n d fuel cell index workspace slot width shadow : Nat}
  {mask machine : Nat}
  {dirty dst src : Nat}

def headerRegs (op : Alu) (w : Registers) (workspace : Nat) :=
  put (put w 9 workspace) 14 (op.plus workspace 2047)

def lowWord (op : Alu) (x : Nat) := op.right (op.left x 32) 32

def residentRegs (op : Alu) (w : Registers) (width : Nat) :=
  let t := put (put w 15 width) 14 (op.mul width (w 11))
  let t := put t 14 (op.left (t 14) 32)
  let t := put t 14 (op.right (t 14) 32)
  let t := put t 14 (op.plus (w 9) (t 14))
  let t := put t 14 (op.plus (t 14) 2047)
  put t 14 (op.plus (t 14) 1033)

def externalRegs (op : Alu) (w : Registers) (table target cell : Nat) :=
  let t := put (put w 15 table) 15 target
  let t := put t 18 (op.plus (w 11) 0)
  let t := put t 11 (op.plus (w 14) 0)
  put (put t 8 (op.plus (w 13) 0)) 1 (address (cell+54))

structure ResidentCode (code : List Insn) (cell : Nat) : Prop where
  workspace : ∀ op w, runSegment code op 2 (cell+38) w =
    .read 8 (op.plus (w 10) 0) fun ws =>
      .tail (address (cell+40)) (headerRegs op w ws)
  payload : ∀ op w, runSegment code op 8 (cell+40) w =
    .read 4 (op.plus (w 14) 1029) fun width =>
      let t := residentRegs op w width
      if t 15 ≥ w 13 then .tail (address (cell+59)) t else .tail (address (cell+48)) t
  external : ∀ op w, runSegment code op 6 (cell+48) w =
    .read 8 (op.plus (w 9) 0) fun table =>
    .read 8 (op.plus table 8) fun target =>
      dispatch code.length (jalrTarget target 0) (externalRegs op w table target cell)
        (runSegment code op 0)
  result : ∀ op w, runSegment code op 3 (cell+54) w =
    let t := resumeArgs op w 18 8
    if w 10 ≠ 0 then .tail (address (cell+69)) t else .tail (address (cell+57)) t
  reject : ∀ op w, runSegment code op 2 (cell+57) w =
    .tail (address (cell+73)) (put w 14 (op.plus 0 0))
  empty : ∀ op w, runSegment code op 1 (cell+59) w =
    if w 13 = 0 then .tail (address (cell+69)) w else .tail (address (cell+60)) w
  setup : ∀ op w, runSegment code op 7 (cell+60) w =
    runSegment code op 2 (cell+65) (moveArgs op w 8 18)
  target : Replay.callTarget code (cell+65) = some (address 49154)
  resume : ∀ op w, runSegment code op 2 (cell+67) w =
    .tail (address (cell+69)) (resumeArgs op w 8 18)
  length : ∀ op w, runSegment code op 3 (cell+69) w =
    let t := lengthRegs op w (w 9)
    .write 2 (op.plus (t 11) 1036) (op.half (w 13)) (.tail (address (cell+72)) t)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.CellWrite
