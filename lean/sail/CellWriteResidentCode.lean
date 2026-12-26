import CellWriteShadowRun

/-! Workspace branch of write_cell, including the indirect store for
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
  put (put (put w 18 workspace) 11 (op.plus 0 15)) 19 (op.plus workspace 2047)

def lowWord (op : Alu) (x : Nat) := op.right (op.left x 32) 32

def residentRegs (op : Alu) (w : Registers) (width : Nat) :=
  let x := op.signed 32 width
  let t := put (put w 13 x) 11 (op.mul x (w 9))
  let t := put t 11 (op.left (t 11) 32)
  let t := put t 11 (op.right (t 11) 32)
  let t := put t 11 (op.plus (w 18) (t 11))
  let t := put t 11 (op.plus (t 11) 2047)
  let t := put t 11 (op.plus (t 11) 1033)
  put (put t 13 (op.left x 32)) 13 (lowWord op x)

def externalRegs (op : Alu) (w : Registers) (table target cell : Nat) :=
  put (put (put (put w 13 table) 14 target) 13 (op.plus (w 8) 0)) 1 (address (cell+58))

structure ResidentCode (code : List Insn) (cell : Nat) : Prop where
  workspace : ∀ op w, runSegment code op 4 (cell+38) w =
    .read 8 (op.plus (w 10) 0) fun ws =>
      let t := headerRegs op w ws
      if w 9 < t 11 then .tail (address (cell+44)) t else .tail (address (cell+42)) t
  payload : ∀ op w, runSegment code op 10 (cell+44) w =
    .read 4 (op.plus (w 19) 1029) fun width =>
      let t := residentRegs op w width
      if t 13 ≥ w 8 then .tail (address (cell+60)) t else .tail (address (cell+54)) t
  external : ∀ op w, runSegment code op 4 (cell+54) w =
    .read 8 (op.plus (w 18) 0) fun table =>
    .read 8 (op.plus table 8) fun target =>
      dispatch code.length (jalrTarget target 0) (externalRegs op w table target cell)
        (runSegment code op 0)
  result : ∀ op w, runSegment code op 1 (cell+58) w =
    if w 10 ≠ 0 then .tail (address (cell+66)) w else .tail (address (cell+59)) w
  reject : ∀ op w, runSegment code op 1 (cell+59) w = .tail (address (cell+70)) w
  empty : ∀ op w, runSegment code op 1 (cell+60) w =
    if w 8 = 0 then .tail (address (cell+66)) w else .tail (address (cell+61)) w
  setup : ∀ op w, runSegment code op 5 (cell+61) w =
    runSegment code op 2 (cell+64) (moveArgs op w)
  target : Replay.callTarget code (cell+64) = some (address 49154)
  length : ∀ op w, runSegment code op 3 (cell+66) w =
    let t := lengthRegs op w (w 18)
    .write 2 (op.plus (t 9) 1036) (op.half (w 8)) (.tail (address (cell+69)) t)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.CellWrite
