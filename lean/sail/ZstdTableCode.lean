import Link.Rodata
import RegScript.RV.Transfer

/-! Instruction boundaries of sequence_table. Only predefined tables
  allocate a stack frame. The FSE reader is a tail call. -/
namespace RegScript.RV64.SailProof.ZstdOp.Table

noncomputable section

def enter (op : Alu) (w : Registers) :=
  let off := op.left (w 13) 2
  let base := op.plus (w 10) off
  put (put (put (put w 16 off) 15 base) 17 (op.plus 0 1)) 15 (op.plus base 12)

def advance (op : Alu) (w : Registers) (src : Nat) :=
  put (put (put w 10 src) 13 (op.plus (w 13) (2^64-1))) 14 (op.plus src 1)

def alphabetPtr (op : Alu) (w : Registers) (x : Nat) :=
  let base := op.plus 0x1a000 (2^64-0x1bc)
  put (put (put (put w 10 x) 11 0x1a000) 11 base) 11 (op.plus base (w 16))

def defaults (op : Alu) (w : Registers) :=
  let logs := op.plus 0x1a000 (2^64-0x1a4)
  let index := op.left (w 13) 3
  let pointers := op.plus 0x1a000 (2^64-0x188)
  let sizes := op.plus 0x1a000 (2^64-0x198)
  let t := put (put (put (put (put w 10 0x1a000) 10 logs) 13 index) 11 0x1a000) 11 pointers
  let u := put (put (put t 13 (op.plus pointers index)) 11 0x1a000) 11 sizes
  put (put u 10 (op.plus logs (w 16))) 16 (op.plus sizes (w 16))

def builder (op : Alu) (w : Registers) (log data size : Nat) :=
  let t := put (put (put w 11 (op.signed 32 log)) 14 data) 13 (op.signed 32 size)
  put (put t 10 (op.plus (w 12) 0)) 12 (op.plus data 0)

def limits (op : Alu) (w : Registers) :=
  let logs := op.plus 0x1a000 (2^64-0x1b0)
  let sizes := op.plus 0x1a000 (2^64-0x1bc)
  let t := put (put (put (put w 10 0x1a000) 10 logs) 13 0x1a000) 13 sizes
  put (put t 10 (op.plus logs (w 16))) 16 (op.plus sizes (w 16))

def reader (op : Alu) (w : Registers) (log size : Nat) :=
  let t := put (put w 13 (op.signed 32 log)) 14 (op.signed 32 size)
  put (put (put t 10 (op.plus (w 11) 0)) 11 (op.plus (w 12) 0)) 12 (op.plus (w 15) 0)

structure Code (code : List Insn) (start build : Nat) : Prop where
  entry : ∀ op w, runSegment code op 5 start w =
    let t := enter op w
    if op.signedKey (t 17) < op.signedKey (w 14) then .tail (address (start+31)) t
    else .tail (address (start+5)) t
  low : ∀ op w, runSegment code op 1 (start+5) w =
    (if w 14 ≠ 0 then .tail (address (start+46)) w else .tail (address (start+6)) w)
  high : ∀ op w, runSegment code op 2 (start+31) w =
    let t := put w 13 (op.plus 0 2)
    if w 14 ≠ op.plus 0 2 then .tail (address (start+67)) t else .tail (address (start+33)) t
  reuse : ∀ op w, runSegment code op 3 (start+67) w =
    .read 1 (op.plus (w 10) 36) fun x =>
      dispatch code.length (jalrTarget (w 1) 0) (put (put w 10 x) 10 (op.mask x 1))
        (runSegment code op 0)
  remaining : ∀ op w, runSegment code op 2 (start+46) w =
    .read 8 (op.plus (w 11) 8) fun n =>
      if n = 0 then .tail (address (start+70)) (put w 13 n)
      else .tail (address (start+48)) (put w 13 n)
  take : ∀ op w, runSegment code op 6 (start+48) w =
    .read 8 (op.plus (w 11) 0) fun src =>
      let t := advance op w src
      .write 8 (op.plus (w 11) 0) (t 14) <|
      .write 8 (op.plus (w 11) 8) (t 13) <|
      if src = 0 then .tail (address (start+29)) t else .tail (address (start+54)) t
  symbol : ∀ op w, runSegment code op 6 (start+54) w =
    .read 1 (op.plus (w 10) 0) fun x =>
      let t := alphabetPtr op w x
      .read 4 (op.plus (t 11) 0) fun n =>
        let u := put t 11 (op.signed 32 n)
        if x ≥ op.signed 32 n then .tail (address (start+70)) u else .tail (address (start+60)) u
  install : ∀ op w, runSegment code op 7 (start+60) w =
    (.write 2 (op.plus (w 12) 0) (op.half 0) <|
    .write 1 (op.plus (w 12) 2) (op.byte (w 10)) <|
    .write 1 (op.plus (w 12) 3) (op.byte 0) <|
    .write 4 (op.plus (w 15) 0) (op.low 0) <|
      let x := op.plus 0 1
      dispatch code.length (jalrTarget (w 1) 0) (put (put w 10 x) 10 (op.mask x 1))
        (runSegment code op 0))
  fail : ∀ op w, runSegment code op 2 (start+70) w =
    dispatch code.length (jalrTarget (w 1) 0) (put w 10 (op.plus 0 0)) (runSegment code op 0)
  returnBit : ∀ op w, runSegment code op 2 (start+29) w =
    dispatch code.length (jalrTarget (w 1) 0) (put w 10 (op.mask (w 10) 1)) (runSegment code op 0)
  save : ∀ op w, runSegment code op 2 (start+6) w =
    let sp := op.plus (w 2) (2^64-16)
    .write 8 (op.plus sp 8) (w 1) (.tail (address (start+8)) (put w 2 sp))
  constants : ∀ op w, runSegment code op 10 (start+8) w =
    .tail (address (start+18)) (defaults op w)
  prepare : ∀ op w, runSegment code op 6 (start+18) w =
    .read 4 (op.plus (w 10) 0) fun log =>
      .read 8 (op.plus (w 13) 0) fun data =>
        .read 4 (op.plus (w 16) 0) fun size =>
          .write 4 (op.plus (w 15) 0) (op.low (op.signed 32 log))
            (.tail (address (start+24)) (builder op w log data size))
  call : Replay.callTarget code (start+24) = some (address build)
  restore : ∀ op w, runSegment code op 3 (start+26) w =
    .read 8 (op.plus (w 2) 8) fun ra =>
      .tail (address (start+29)) (put (put (put w 10 (op.plus 0 1)) 1 ra) 2 (op.plus (w 2) 16))
  bounds : ∀ op w, runSegment code op 6 (start+33) w =
    .tail (address (start+39)) (limits op w)
  read : ∀ op w, runSegment code op 5 (start+39) w =
    .read 4 (op.plus (w 10) 0) fun log =>
      .read 4 (op.plus (w 16) 0) fun size =>
        .tail (address (start+44)) (reader op w log size)
  tail : ∀ op w, runSegment code op 2 (start+44) w =
    let upper := auipc (address (start+44)) 0
    dispatch code.length (jalrTarget upper 0x438) (put w 6 upper) (runSegment code op 0)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Table
