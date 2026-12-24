import Link.Epilogue
import Link.Spills
import RegScript.RV.Transfer

/-! The compressed_block prologue and inlined literal-section parser.
  The first byte determines whether this is raw, RLE, or entropy coded.
  Short input can fail before any load other than the first byte. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

def slots : List (Nat × Nat) :=
  [(1,840),(8,832),(9,824),(18,816),(19,808),(20,800),(21,792),(22,784),
   (23,776),(24,768),(25,760),(26,752),(27,744)]

def header (op : Alu) (w : Registers) (b : Nat) :=
  let top := op.left b 60
  let r := put (put (put (put w 8 b) 17 (op.plus 0 1)) 16 top) 15 (op.mask b 3)
  put r 19 (op.right top 62)

def entropy (op : Alu) (w : Registers) :=
  let emptyFlag := op.ltU (w 19) 1
  let n := op.plus (w 19) emptyFlag
  put (put (put w 16 emptyFlag) 16 n) 16 (op.plus n 2)

structure EntryCode (code : List Insn) (start : Nat) : Prop where
  gate : ∀ op w, runSegment code op 1 start w =
    (if w 12 = 0 then .tail (address (start+35)) w else .tail (address (start+1)) w)
  empty : ∀ op w, runSegment code op 2 (start+35) w =
    dispatch code.length (jalrTarget (w 1) 0) (put w 10 (op.plus 0 0)) (runSegment code op 0)
  save : ∀ op w, runSegment code op 14 (start+1) w =
    let sp := op.plus (w 2) (2^64-848)
    Spill.save op w sp (.tail (address (start+15)) (put w 2 sp)) slots
  tag : ∀ op w, runSegment code op 7 (start+15) w =
    .read 1 (op.plus (w 11) 0) fun b =>
      let t := header op w b
      .write 4 (op.plus (w 2) 104) (op.low (op.mask b 3)) <|
      if op.plus 0 1 < op.mask b 3 then .tail (address (start+37)) t
      else .tail (address (start+22)) t
  width : ∀ op w, runSegment code op 2 (start+22) w =
    let t := put w 16 (op.mask (w 8) 4)
    if op.mask (w 8) 4 = 0 then .tail (address (start+26)) t
    else .tail (address (start+24)) t
  wide : ∀ op w, runSegment code op 2 (start+24) w =
    let n := op.plus (w 19) 3
    .tail (address (start+26)) (put (put w 19 n) 17 (op.right n 1))
  check : ∀ op w, runSegment code op 1 (start+26) w =
    (if w 12 < w 17 then .tail (address (start+502)) w else .tail (address (start+27)) w)
  coded : ∀ op w, runSegment code op 4 (start+37) w =
    let t := entropy op w
    if w 12 < t 16 then .tail (address (start+502)) t else .tail (address (start+41)) t

structure ReturnCode (code : List Insn) (start : Nat) : Prop where
  reject : ∀ op w, runSegment code op 1 (start+502) w =
    .tail (address (start+503)) (put w 11 (op.plus 0 0))
  pop : ∀ op w, runSegment code op 13 (start+503) w =
    Spill.restore op (w 2) (.tail (address (start+516))) slots w
  ret : ∀ op w, runSegment code op 3 (start+516) w =
    dispatch code.length (jalrTarget (w 1) 0)
      (put (put w 2 (op.plus (w 2) 848)) 10 (op.plus (w 11) 0)) (runSegment code op 0)

def consume (op : Alu) (w : Registers) :=
  put (put (put w 16 (op.plus (w 11) (w 17))) 12 (op.minus (w 12) (w 17))) 5 (op.plus 0 1)

def medium (op : Alu) (w : Registers) (b : Nat) :=
  let hi := op.left b 8
  let pair := op.join hi (w 8)
  put (put (put (put (put w 5 b) 5 hi) 8 pair) 8 (op.right pair 4)) 5 (op.plus 0 3)

structure PlainCode (code : List Insn) (start : Nat) : Prop where
  advance : ∀ op w, runSegment code op 6 (start+27) w =
    let t := consume op w
    .write 8 (op.plus (w 2) 192) (t 16) <|
    .write 8 (op.plus (w 2) 200) (t 12) <|
    if w 17 ≠ op.plus 0 1 then .tail (address (start+111)) t
    else .tail (address (start+33)) t
  short : ∀ op w, runSegment code op 2 (start+33) w =
    .tail (address (start+121)) (put w 8 (op.right (w 8) 3))
  pair : ∀ op w, runSegment code op 7 (start+111) w =
    .read 1 (op.plus (w 11) 1) fun b =>
      let t := medium op w b
      .write 4 (op.plus (w 2) 108) (op.low (t 8)) <|
      if w 17 ≠ op.plus 0 3 then .tail (address (start+122)) t
      else .tail (address (start+118)) t
  third : ∀ op w, runSegment code op 3 (start+118) w =
    .read 1 (op.plus (w 11) 2) fun b =>
      let hi := op.left b 12
      .tail (address (start+121)) (put (put (put w 11 b) 11 hi) 8 (op.join hi (w 8)))
  length : ∀ op w, runSegment code op 1 (start+121) w =
    .write 4 (op.plus (w 2) 108) (op.low (w 8)) (.tail (address (start+122)) w)
  limit : ∀ op w, runSegment code op 1 (start+122) w =
    (if w 14 < w 8 then .tail (address (start+502)) w else .tail (address (start+123)) w)
  kind : ∀ op w, runSegment code op 2 (start+123) w =
    let r := put w 11 (op.plus (w 8) 0)
    if w 15 = 0 then .tail (address (start+126)) r else .tail (address (start+125)) r
  rle : ∀ op w, runSegment code op 1 (start+125) w =
    .tail (address (start+126)) (put w 11 (op.plus 0 1))
  check : ∀ op w, runSegment code op 1 (start+126) w =
    (if w 12 < w 11 then .tail (address (start+502)) w else .tail (address (start+127)) w)

def payload (op : Alu) (w : Registers) :=
  put (put w 9 (op.plus (w 16) (w 11))) 18 (op.minus (w 12) (w 11))

def count (op : Alu) (w : Registers) (b : Nat) :=
  put (put (put w 26 b) 15 (op.addWord (w 8) 0)) 18 (op.plus (w 18) (2^64-1))

structure SequenceCode (code : List Insn) (start emit : Nat) : Prop where
  data : ∀ op w, runSegment code op 4 (start+127) w =
    let t := payload op w
    .write 8 (op.plus (w 2) 96) (w 16) <|
    if t 18 = 0 then .tail (address (start+502)) t else .tail (address (start+131)) t
  head : ∀ op w, runSegment code op 4 (start+131) w =
    .read 1 (op.plus (w 9) 0) fun b =>
      let t := count op w b
      if b = 0 then .tail (address (start+242)) t else .tail (address (start+135)) t
  trailing : ∀ op w, runSegment code op 2 (start+242) w =
    let t := put w 11 (op.plus 0 0)
    if w 18 ≠ 0 then .tail (address (start+503)) t else .tail (address (start+244)) t
  zero : ∀ op w, runSegment code op 1 (start+244) w =
    (if w 15 = 0 then .tail (address (start+503)) w else .tail (address (start+245)) w)
  args : ∀ op w, runSegment code op 3 (start+245) w =
    .tail (address (start+248)) (put (put (put w 12 (op.plus (w 2) 96))
      11 (op.plus (w 13) 0)) 13 (op.plus (w 15) 0))
  call : Replay.callTarget code (start+248) = some (address emit)
  done : ∀ op w, runSegment code op 2 (start+250) w =
    .tail (address (start+503)) (put w 11 (op.plus (w 10) 0))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
