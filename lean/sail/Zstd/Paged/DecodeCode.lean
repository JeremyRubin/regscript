import ZstdPC
import Link.Image
import RegScript.RV.Transfer

/-! Loop boundaries for the linked multi-block decoder. Offsets refer
    to the common decoder at word ZstdPC.decode. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def highLimit := sx 32 (0xfffe0*4096)

def loopRegs (op : Alu) (w : Registers) (data : Nat) :=
  let budget := op.right (w 14) 10
  let t := put (put (put w 14 budget) 19 data) 21 (op.plus 0 3)
  put (put (put t 22 (op.addWord budget 1)) 23 highLimit) 24 (op.plus highLimit (2^64-8))

def kindRegs (op : Alu) (w : Registers) (lo : Nat) :=
  let shifted := op.left lo 61
  put (put (put (put w 26 lo) 10 shifted) 25 (op.right shifted 62)) 10 (op.plus 0 0)

def sizeRegs (op : Alu) (w : Registers) (mid hi : Nat) :=
  let t := put (put w 11 mid) 13 hi
  let u := put (put t 11 (op.left mid 8)) 13 (op.left hi 16)
  let b := op.join (op.left mid 8) (op.left hi 16)
  let x := op.join b (w 26)
  put (put (put u 11 b) 11 x) 13 (op.plus x (w 24))

def payloadRegs (op : Alu) (w : Registers) :=
  let n := op.right (w 11) 3
  put (put (put w 18 n) 10 (op.plus 0 1)) 27 (op.plus n 0)

def limitRegs (op : Alu) (w : Registers) (pos size : Nat) :=
  let p := op.signed 32 pos
  let n := op.signed 32 size
  put (put (put (put w 10 p) 11 n) 20 (op.subWord n p)) 10 16384

def startRegs (op : Alu) (w : Registers) :=
  put (put w 19 (op.plus (w 19) 3)) 10 (op.plus 0 2)

structure HeaderCode (code : List Insn) (d : Nat) : Prop where
  init : ∀ op w, runSegment code op 7 (d+44) w =
    .read 8 (op.plus (w 2) 136) fun data => .tail (address (d+64)) (loopRegs op w data)
  count : ∀ op w, runSegment code op 2 (d+64) w =
    let t := put w 10 (op.plus 0 0)
    if w 22 = 0 then .tail (address (d+127)) t else .tail (address (d+66)) t
  room : ∀ op w, runSegment code op 1 (d+66) w =
    if w 12 < w 21 then .tail (address (d+127)) w else .tail (address (d+67)) w
  data : ∀ op w, runSegment code op 1 (d+67) w =
    if w 19 = 0 then .tail (address (d+126)) w else .tail (address (d+68)) w
  kind : ∀ op w, runSegment code op 5 (d+68) w =
    .read 1 (op.plus (w 19) 0) fun lo =>
      let t := kindRegs op w lo
      if t 25 = t 21 then .tail (address (d+127)) t else .tail (address (d+73)) t
  size : ∀ op w, runSegment code op 8 (d+73) w =
    .read 1 (op.plus (w 19) 1) fun mid =>
    .read 1 (op.plus (w 19) 2) fun hi =>
      let t := sizeRegs op w mid hi
      if t 13 < t 23 then .tail (address (d+127)) t else .tail (address (d+81)) t
  payload : ∀ op w, runSegment code op 4 (d+81) w =
    let t := payloadRegs op w
    if t 25 ≠ t 10 then .tail (address (d+86)) t else .tail (address (d+85)) t
  rle : ∀ op w, runSegment code op 1 (d+85) w =
    .tail (address (d+86)) (put w 27 (op.plus 0 1))
  fits : ∀ op w, runSegment code op 2 (d+86) w =
    let t := put w 9 (op.plus (w 12) (2^64-3))
    if t 9 < t 27 then .tail (address (d+126)) t else .tail (address (d+88)) t
  limit : ∀ op w, runSegment code op 5 (d+88) w =
    .read 4 (op.plus (w 8) 8) fun pos =>
    .read 4 (op.plus (w 8) 12) fun size =>
      let t := limitRegs op w pos size
      if t 20 < t 10 then .tail (address (d+94)) t else .tail (address (d+93)) t
  clamp : ∀ op w, runSegment code op 1 (d+93) w =
    .tail (address (d+94)) (put w 20 16384)
  dispatch : ∀ op w, runSegment code op 3 (d+94) w =
    let t := startRegs op w
    if t 25 = t 10 then .tail (address (d+51)) t else .tail (address (d+97)) t

def compressedRegs (op : Alu) (w : Registers) :=
  let t := put (put (put w 10 (op.plus (w 2) 96)) 11 (op.plus (w 19) 0)) 12 (op.plus (w 18) 0)
  put (put t 13 (op.plus (w 8) 0)) 14 (op.plus (w 20) 0)

def nextRegs (op : Alu) (w : Registers) :=
  let t := put (put w 19 (op.plus (w 19) (w 27))) 12 (op.minus (w 9) (w 27))
  put (put t 10 (op.mask (w 26) 1)) 22 (op.addWord (w 22) (2^64-1))

def literalRegs (op : Alu) (w : Registers) :=
  let t := put (put w 10 (op.plus (w 2) 96)) 12 (op.plus (w 2) 0)
  put (put t 11 (op.plus (w 8) 0)) 13 (op.plus (w 18) 0)

structure CallsCode (code : List Insn) (d : Nat) : Prop where
  block : ∀ op w, runSegment code op 5 (d+51) w =
    .tail (address (d+56)) (compressedRegs op w)
  compressed : Replay.callTarget code (d+56) = some (address ZstdPC.block)
  status : ∀ op w, runSegment code op 1 (d+58) w =
    if w 10 = 0 then .tail (address (d+127)) w else .tail (address (d+59)) w
  next : ∀ op w, runSegment code op 5 (d+59) w =
    let t := nextRegs op w
    if t 10 ≠ 0 then .tail (address (d+125)) t else .tail (address (d+64)) t
  scratch : ∀ op w, runSegment code op 3 (d+97) w =
    .tail (address (d+100)) (put (put (put w 12 (op.plus 0 80)) 10 (op.plus (w 2) 16))
      11 (op.plus 0 0))
  clear : Replay.callTarget code (d+100) = some (address 49153)
  plain : ∀ op w, runSegment code op 4 (d+102) w =
    (.write 8 (op.plus (w 2) 0) (w 19) <|
    .write 4 (op.plus (w 2) 8) (op.low (w 25)) <|
    .write 4 (op.plus (w 2) 12) (op.low (w 18)) <|
    if w 20 < w 18 then .tail (address (d+126)) w else .tail (address (d+106)) w)
  emit : ∀ op w, runSegment code op 4 (d+106) w =
    .tail (address (d+110)) (literalRegs op w)
  literals : Replay.callTarget code (d+110) = some (address ZstdPC.emit)
  emitted : ∀ op w, runSegment code op 1 (d+112) w =
    if w 10 ≠ 0 then .tail (address (d+59)) w else .tail (address (d+113)) w
  failure : ∀ op w, runSegment code op 1 (d+113) w = .tail (address (d+127)) w
  final : ∀ op w, runSegment code op 1 (d+125) w =
    if w 12 = 0 then .tail (address (d+120)) w else .tail (address (d+126)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
