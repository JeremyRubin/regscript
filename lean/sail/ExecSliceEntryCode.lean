import ExecSliceFrame
import WalkOperandFields
import WalkSliceScan

/-! The two-byte compact selector is distinguished from the three-byte
  short form by inspecting its first byte before calling rs_take. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseSliceFields

def compact : Form → Bytes → Bool
  | .short, raw => Extensions.Packing.sliceTag (raw.headD 0)
  | _, _ => false

def spanSize (form : Form) (raw : Bytes) :=
  if compact form raw then 2 else size form

def resume (form : Form) (raw : Bytes) :=
  if compact form raw then 70 else afterTake form

def select (op : Alu) (w : Registers) (pos : Nat) :=
  let t := put (put w 8 (op.plus (w 13) 0)) 19 (op.plus (w 12) 0)
  let t := put (put t 18 (op.plus (w 11) 0)) 21 pos
  put (put (put t 11 (op.mask (w 12) (2^64-2))) 12 (op.plus 0 22)) 9 (op.plus (w 10) 0)

def callArgs (op : Alu) (w : Registers) :=
  put (put w 12 (op.plus (w 2) 8)) 10 (op.plus (w 18) 0)

def inspect (op : Alu) (w : Registers) (p f : Nat) :=
  let t := put (put w 10 p) 10 (op.plus p (w 21))
  put (put (put t 10 f) 12 (op.mask f 15)) 13 (op.plus 0 15)

def maskRegs (op : Alu) (w : Registers) :=
  put (put w 10 (op.mask (w 10) 176)) 12 (op.plus 0 128)

structure EntryCode (code : List Insn) (slice take : Nat) : Prop extends Layout code slice where
  init : ∀ op w, runSegment code op 8 (slice+12) w =
    .read 8 (op.plus (w 11) 16) fun pos =>
      let t := select op w pos
      if t 11 ≠ t 12 then .tail (address (slice+51)) t else .tail (address (slice+20)) t
  program : ∀ op w, runSegment code op 5 (slice+20) w =
    runSegment code op 2 (slice+23) (callArgs op (put w 11 (op.plus 0 4)))
  mode : ∀ op w, runSegment code op 2 (slice+51) w =
    let t := put w 10 (op.plus 0 48)
    if w 19 ≠ op.plus 0 48 then .tail (address (slice+93)) t else .tail (address (slice+53)) t
  remaining : ∀ op w, runSegment code op 3 (slice+53) w =
    .read 8 (op.plus (w 18) 8) fun len =>
      let t := put (put w 10 len) 11 (op.plus 0 3)
      if w 21 ≥ len then .tail (address (slice+94)) t else .tail (address (slice+56)) t
  tag : ∀ op w, runSegment code op 6 (slice+56) w =
    .read 8 (op.plus (w 18) 0) fun p =>
    .read 1 (op.plus (op.plus p (w 21)) 0) fun f =>
      let t := inspect op w p f
      if t 12 ≠ t 13 then .tail (address (slice+94)) t else .tail (address (slice+62)) t
  mask : ∀ op w, runSegment code op 3 (slice+62) w =
    let t := maskRegs op w
    if t 10 = t 12 then .tail (address (slice+94)) t else .tail (address (slice+65)) t
  tiny : ∀ op w, runSegment code op 5 (slice+65) w =
    runSegment code op 2 (slice+68) (callArgs op (put w 11 (op.plus 0 2)))
  scalar : ∀ op w, runSegment code op 1 (slice+93) w =
    .tail (address (slice+94)) (put w 11 (op.plus 0 4))
  span : ∀ op w, runSegment code op 4 (slice+94) w =
    runSegment code op 2 (slice+96) (callArgs op w)
  programCall : Replay.callTarget code (slice+23) = some (address take)
  tinyCall : Replay.callTarget code (slice+68) = some (address take)
  scalarCall : Replay.callTarget code (slice+96) = some (address take)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
