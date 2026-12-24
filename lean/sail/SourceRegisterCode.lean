import SourceSelect

/-! Register lookup in rs_source. Dirty registers use the shadow.
  The workspace path branches to an external fetch for oversized cells. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def dirtyRegs (op : Alu) (w : Registers) (dirty : Nat) :=
  let t := put w 14 dirty
  let t := put t 14 (op.shift (t 14) (w 11))
  put t 14 (op.mask (t 14) 1)

def shadowRegs (op : Alu) (w : Registers) (p : Nat) :=
  let t := put w 10 p
  let t := put t 12 (op.left (w 11) 3)
  let t := put t 14 (op.left (w 11) 9)
  let t := put t 11 (op.left (w 11) 1)
  let t := put t 12 (op.plus (t 14) (t 12))
  put t 11 (op.plus (t 10) (t 11))

def lengthRegs (op : Alu) (w : Registers) (width : Nat) :=
  let t := put w 15 (op.signed 32 width)
  let t := put t 12 (op.left (w 11) 1)
  put t 12 (op.plus (t 14) (t 12))

def dataRegs (op : Alu) (w : Registers) (len : Nat) :=
  let t := put w 12 len
  let t := put t 11 (op.mul (t 15) (w 11))
  let t := put t 11 (op.left (t 11) 32)
  let t := put t 11 (op.right (t 11) 32)
  let t := put t 11 (op.plus (t 14) (t 11))
  let t := put t 11 (op.plus (t 11) 2047)
  put t 11 (op.plus (t 11) 2033)

structure RegisterCode (code : List Insn) (source : Nat) : Prop where
  pool : ∀ op w, runSegment code op 2 (source+3) w =
    .read 8 (op.plus (w 10) 352) fun p =>
      if p = 0 then .tail (address (source+31)) (put w 12 p)
      else .tail (address (source+5)) (put w 12 p)
  dirty : ∀ op w, runSegment code op 4 (source+5) w =
    .read 2 (op.plus (w 12) 1874) fun flags =>
      let t := dirtyRegs op w flags
      if t 14 = 0 then .tail (address (source+31)) t else .tail (address (source+9)) t
  shadow : ∀ op w, runSegment code op 10 (source+9) w =
    .read 8 (op.plus (w 12) 1864) fun p =>
      let t := shadowRegs op w p
      .read 2 (op.plus (t 11) 0) fun n =>
        let u := put (put t 11 n) 10 (op.plus (t 10) (t 12))
        .tail (address (source+116)) (put u 10 (op.plus (u 10) 30))
  workspace : ∀ op w, runSegment code op 2 (source+31) w =
    .read 8 (op.plus (w 10) 0) fun p =>
      .tail (address (source+33)) (put (put w 14 p) 12 (op.plus p 2047))
  lengths : ∀ op w, runSegment code op 3 (source+33) w =
    .read 4 (op.plus (w 12) 2009) fun width =>
      .tail (address (source+36)) (lengthRegs op w width)
  data : ∀ op w, runSegment code op 8 (source+36) w =
    .read 2 (op.plus (w 12) 2016) fun n =>
      let t := dataRegs op w n
      if t 12 ≤ t 15 then .tail (address (source+59)) t else .tail (address (source+44)) t
  write : ∀ op w, runSegment code op 4 (source+59) w =
    (.write 8 (op.plus (w 13) 0) (w 11) <|
    .write 8 (op.plus (w 13) 8) (w 12) <|
      dispatch code.length (jalrTarget (w 1) 0) (put w 10 (op.plus 0 1)) (runSegment code op 0))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
