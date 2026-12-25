import ExecSegmentChargeCode

/-! The release plural path removes a suffix of bank zero. It emits
  spans in forward order and leaves their payloads in the ring. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def rowRegs (op : Alu) (w : Registers) (off cap first stride lengths : Nat) :=
  let t := put (put w 17 (op.subWord (w 16) (w 24))) 12 off
  let t := put (put t 13 (op.signed 32 cap)) 5 (op.signed 32 first)
  put (put (put t 14 stride) 15 lengths) 6 (op.plus (w 11) (2^64-128))

def suffixRegs (op : Alu) (w : Registers) :=
  let x := op.left (w 6) 32
  let r := op.right x 32
  let n := op.plus (w 25) r
  let out := op.left (w 25) 4
  let f := op.plus (w 16) (w 5)
  let endPtr := op.plus (w 22) out
  let addend := op.right x 28
  let d := op.subWord f (w 11)
  let t := put (put (put w 6 x) 17 r) 17 n
  let t := put (put (put t 25 out) 5 f) 16 (op.plus (w 21) out)
  let t := put (put (put t 7 endPtr) 6 addend) 25 (op.plus n 1)
  put (put (put t 11 d) 11 (op.addWord d 127)) 17 (op.plus endPtr addend)

def ringIndex (op : Alu) (i cap : Nat) :=
  op.subWord i (op.mask (op.plus (op.ltU i cap) (2^64-1)) cap)

def ringRegs (op : Alu) (w : Registers) (arena : Nat) :=
  let lt := op.ltU (w 11) (w 13)
  let mask := op.plus lt (2^64-1)
  let wrap := op.mask mask (w 13)
  let index := op.subWord (w 11) wrap
  let origin := op.plus arena (w 12)
  let prod := op.mul index (w 14)
  let word := op.left prod 32
  let bytes := op.right word 32
  let t := put (put (put w 5 arena) 6 lt) 6 mask
  let t := put (put (put t 6 wrap) 6 index) 5 origin
  let t := put (put (put t 7 prod) 7 word) 7 bytes
  put t 5 (op.plus origin bytes)

def tableRegs (op : Alu) (w : Registers) (size : Nat) :=
  let x := op.left (w 6) 32
  let y := op.right x 31
  put (put (put (put w 6 x) 6 y) 6 (op.plus (w 15) y)) 6 size

def prefixRegs (op : Alu) (w : Registers) (hi lo : Nat) :=
  let x := op.left hi 8
  let t := put (put (put w 6 hi) 7 lo) 6 x
  put (put t 6 (op.join x lo)) 5 (op.plus (w 5) 2)

structure PluralCode (code : List Insn) (start : Nat) : Prop where
  pool : ∀ op w, runSegment code op 3 (start+72) w =
    .read 8 (op.plus (w 8) 352) fun p =>
      let t := put (put w 10 p) 24 (op.plus (w 11) (2^64-127))
      if p = 0 then .tail (address (start+142)) t else .tail (address (start+75)) t
  rows : ∀ op w, runSegment code op 2 (start+75) w =
    .read 4 (op.plus (w 10) 1540) fun n =>
      let t := put w 12 (op.signed 32 n)
      if t 12 = 0 then .tail (address (start+23)) t else .tail (address (start+77)) t
  limit : ∀ op w, runSegment code op 2 (start+77) w =
    let t := put w 12 (op.plus (w 25) (w 24))
    if w 27 < t 12 then .tail (address (start+23)) t else .tail (address (start+79)) t
  available : ∀ op w, runSegment code op 2 (start+79) w =
    .read 4 (op.plus (w 10) 12) fun n =>
      let t := put w 16 (op.signed 32 n)
      if t 16 < w 24 then .tail (address (start+23)) t else .tail (address (start+81)) t
  shorten : ∀ op w, runSegment code op 8 (start+81) w =
    .read 4 (op.plus (w 10) 0) fun off =>
    .read 4 (op.plus (w 10) 4) fun cap =>
    .read 4 (op.plus (w 10) 8) fun first =>
    .read 4 (op.plus (w 10) 20) fun stride =>
    .read 8 (op.plus (w 10) 1560) fun lengths =>
      let t := rowRegs op w off cap first stride lengths
      .write 4 (op.plus (w 10) 12) (op.low (t 17)) (.tail (address (start+89)) t)
  beginLoop : ∀ op w, runSegment code op 13 (start+89) w =
    .tail (address (start+111)) (suffixRegs op w)
  table : ∀ op w, runSegment code op 4 (start+102) w =
    .read 2 (op.plus (op.plus (w 15) (op.right (op.left (w 6) 32) 31)) 0) fun size =>
      .tail (address (start+106)) (tableRegs op w size)
  emit : ∀ op w, runSegment code op 5 (start+106) w =
    let t := put (put w 16 (op.plus (w 16) 16)) 11 (op.addWord (w 11) 1)
    .write 8 (op.plus (w 16) (2^64-8)) (w 5) <|
    .write 8 (op.plus (w 16) 0) (w 6) <|
      if t 16 = w 17 then .tail (address (start+60)) t else .tail (address (start+111)) t
  slot : ∀ op w, runSegment code op 11 (start+111) w =
    .read 8 (op.plus (w 10) 1584) fun arena =>
      let t := ringRegs op w arena
      if w 15 ≠ 0 then .tail (address (start+102)) t else .tail (address (start+122)) t
  width : ∀ op w, runSegment code op 3 (start+122) w =
    .read 4 (op.plus (w 10) 16) fun size =>
      let t := put (put w 6 (op.signed 32 size)) 7 (op.addWord (w 14) 0)
      if t 7 ≠ t 6 then .tail (address (start+127)) t else .tail (address (start+125)) t
  fixed : ∀ op w, runSegment code op 2 (start+125) w =
    .tail (address (start+106)) (put w 6 (op.plus (w 14) 0))
  prefixed : ∀ op w, runSegment code op 6 (start+127) w =
    .read 1 (op.plus (w 5) 1) fun hi =>
    .read 1 (op.plus (w 5) 0) fun lo =>
      .tail (address (start+106)) (prefixRegs op w hi lo)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
