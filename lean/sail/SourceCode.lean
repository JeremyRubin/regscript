import Link.Image
import Link.Rodata

/-! Blocks of rs_source for selector dispatch, small literals,
  zero spans and the active loop ordinal. The register and deque
  paths stop at their respective lookup blocks. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def headRegs (op : Alu) (w : Registers) :=
  put (put w 13 (op.plus (w 12) 0)) 12 (op.plus 0 14)

def literalRegs (op : Alu) (w : Registers) :=
  let t := put w 10 0x1b000
  let t := put t 10 (op.plus (t 10) 0x2bc)
  let t := put t 11 (op.plus (t 10) (t 11))
  put (put t 10 (op.plus 0 1)) 11 (op.plus (t 11) (2^64-16))

def tableRegs (op : Alu) (w : Registers) :=
  let t := put w 11 (op.mask (w 11) 15)
  let t := put (put t 11 (op.left (t 11) 1)) 10 0x1b000
  let t := put t 10 (op.plus (t 10) 0x3cc)
  put t 10 (op.plus (t 10) (t 11))

def signedRegs (op : Alu) (w : Registers) :=
  let t := put w 12 (op.left (w 11) 56)
  put (put t 12 (srai (t 12) 56)) 14 (op.plus 0 64)

structure Code (code : List Insn) (source : Nat) : Prop where
  head : ∀ op w, runSegment code op 3 source w =
    let t := headRegs op w
    if t 12 < w 11 then .tail (address (source+19)) t else .tail (address (source+3)) t
  gap : ∀ w, runSegment code rv 2 (source+19) w =
    if w 11 = 15 then .tail (address (source+47)) (put w 12 15)
    else .tail (address (source+21)) (put w 12 15)
  limit : ∀ w, runSegment code rv 2 (source+21) w =
    if 31 < w 11 then .tail (address (source+47)) (put w 12 31)
    else .tail (address (source+23)) (put w 12 31)
  literal : ∀ op w, runSegment code op 5 (source+23) w =
    .tail (address (source+28)) (literalRegs op w)
  one : ∀ op w, runSegment code op 3 (source+28) w =
    (.write 8 (op.plus (w 13) 0) (w 11) <|
    .write 8 (op.plus (w 13) 8) (w 10) <|
      dispatch code.length (jalrTarget (w 1) 0) w (runSegment code op 0))
  zeros : ∀ op w, runSegment code op 3 (source+47) w =
    let t := put (put w 12 (op.mask (w 11) 240)) 14 (op.plus 0 32)
    if t 12 ≠ t 14 then .tail (address (source+63)) t else .tail (address (source+50)) t
  pool : ∀ op w, runSegment code op 2 (source+50) w =
    .read 8 (op.plus (w 10) 352) fun p =>
      if p = 0 then .tail (address (source+113)) (put w 10 p)
      else .tail (address (source+52)) (put w 10 p)
  table : ∀ op w, runSegment code op 7 (source+52) w =
    let t := tableRegs op w
    .read 2 (op.plus (t 10) 0) fun n => .tail (address (source+114)) (put t 11 n)
  ordinal : ∀ w, runSegment code rv 2 (source+63) w =
    if w 11 ≠ 48 then .tail (address (source+70)) (put w 12 48)
    else .tail (address (source+65)) (put w 12 48)
  active : ∀ op w, runSegment code op 2 (source+65) w =
    .read 1 (op.plus (w 10) 73) fun flag =>
      if flag = 0 then .tail (address (source+141)) (put w 11 flag)
      else .tail (address (source+67)) (put w 11 flag)
  current : ∀ op w, runSegment code op 3 (source+67) w =
    .tail (address (source+28)) (put (put w 11 (op.plus (w 10) 72)) 10 (op.plus 0 1))
  bank : ∀ op w, runSegment code op 4 (source+70) w =
    let t := signedRegs op w
    if op.signedKey (t 12) < op.signedKey (t 14) then .tail (address (source+141)) t
    else .tail (address (source+74)) t
  zeroPtr : ∀ w, runSegment code rv 2 (source+114) w =
    .tail (address (source+116)) (put (put w 10 0x1b000) 10 0x1b2cc)
  span : ∀ op w, runSegment code op 4 (source+116) w =
    (.write 8 (op.plus (w 13) 0) (w 10) <|
    .write 8 (op.plus (w 13) 8) (w 11) <|
      dispatch code.length (jalrTarget (w 1) 0) (put w 10 (op.plus 0 1)) (runSegment code op 0))
  reject : ∀ w, runSegment code rv 2 (source+141) w =
    dispatch code.length (jalrTarget (w 1) 0) (put w 10 0) (runSegment code rv 0)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
