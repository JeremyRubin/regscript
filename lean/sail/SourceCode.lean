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
  let t := put w 10 0x1a000
  let t := put t 10 (op.plus (t 10) (2^64-1324))
  let t := put t 11 (op.plus (t 10) (t 11))
  put (put t 10 (op.plus 0 1)) 11 (op.plus (t 11) (2^64-16))

def tableRegs (op : Alu) (w : Registers) :=
  let t := put w 11 (op.mask (w 11) 15)
  let t := put t 10 0x1a000
  let t := put t 10 (op.plus (t 10) (2^64-1052))
  let t := put t 11 (op.left (t 11) 1)
  put t 10 (op.plus (t 10) (t 11))

def signedRegs (op : Alu) (w : Registers) :=
  let t := put w 12 (op.left (w 11) 56)
  put (put t 12 (srai (t 12) 56)) 14 (op.plus 0 64)

structure Code (code : List Insn) (source : Nat) : Prop where
  head : ∀ op w, runSegment code op 3 source w =
    let t := headRegs op w
    if t 12 < w 11 then .tail (address (source+21)) t else .tail (address (source+3)) t
  gap : ∀ w, runSegment code rv 2 (source+21) w =
    if w 11 = 15 then .tail (address (source+33)) (put w 12 15)
    else .tail (address (source+23)) (put w 12 15)
  limit : ∀ w, runSegment code rv 2 (source+23) w =
    if 31 < w 11 then .tail (address (source+33)) (put w 12 31)
    else .tail (address (source+25)) (put w 12 31)
  literal : ∀ op w, runSegment code op 5 (source+25) w =
    .tail (address (source+30)) (literalRegs op w)
  one : ∀ op w, runSegment code op 3 (source+30) w =
    (.write 8 (op.plus (w 13) 0) (w 11) <|
    .write 8 (op.plus (w 13) 8) (w 10) <|
      dispatch code.length (jalrTarget (w 1) 0) w (runSegment code op 0))
  zeros : ∀ op w, runSegment code op 3 (source+33) w =
    let t := put (put w 12 (op.mask (w 11) 240)) 14 (op.plus 0 32)
    if t 12 ≠ t 14 then .tail (address (source+64)) t else .tail (address (source+36)) t
  table : ∀ op w, runSegment code op 6 (source+36) w =
    let t := tableRegs op w
    .read 2 (op.plus (t 10) 0) fun n => .tail (address (source+42)) (put t 10 n)
  ordinal : ∀ w, runSegment code rv 2 (source+64) w =
    if w 11 ≠ 48 then .tail (address (source+75)) (put w 12 48)
    else .tail (address (source+66)) (put w 12 48)
  active : ∀ op w, runSegment code op 2 (source+66) w =
    .read 1 (op.plus (w 10) 65) fun flag =>
      if flag = 0 then .tail (address (source+158)) (put w 11 flag)
      else .tail (address (source+68)) (put w 11 flag)
  current : ∀ op w, runSegment code op 3 (source+68) w =
    .tail (address (source+30)) (put (put w 11 (op.plus (w 10) 64)) 10 (op.plus 0 1))
  bank : ∀ op w, runSegment code op 4 (source+75) w =
    let t := signedRegs op w
    if op.signedKey (t 12) < op.signedKey (t 14) then .tail (address (source+158)) t
    else .tail (address (source+79)) t
  zeroPtr : ∀ w, runSegment code rv 2 (source+42) w =
    .tail (address (source+44)) (put (put w 11 0x1a000) 11 0x19ae4)
  zeroWrite : ∀ op w, runSegment code op 4 (source+44) w =
    (.write 8 (op.plus (w 13) 0) (w 11) <|
    .write 8 (op.plus (w 13) 8) (w 10) <|
      dispatch code.length (jalrTarget (w 1) 0) (put w 10 (op.plus 0 1)) (runSegment code op 0))
  span : ∀ op w, runSegment code op 4 (source+17) w =
    (.write 8 (op.plus (w 13) 0) (w 10) <|
    .write 8 (op.plus (w 13) 8) (w 11) <|
      dispatch code.length (jalrTarget (w 1) 0) (put w 10 (op.plus 0 1)) (runSegment code op 0))
  reject : ∀ w, runSegment code rv 2 (source+158) w =
    dispatch code.length (jalrTarget (w 1) 0) (put w 10 0) (runSegment code rv 0)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
