import BatchPaymentWrite
import SourceBankMemory

/-! Linked visitor and rs_deque_peek segments after rs_cursor has
    established the selected bank and its live age. -/
namespace RegScript.RV64.SailProof.Batch.Peek

open BatchId

noncomputable section

def rowRegs (alu : Alu) (w : Registers) :=
  let wide := alu.left (w 11) 32
  let x := alu.right wide 29
  let y := alu.right wide 27
  let diff := alu.minus y x
  put (put (put (put (put w 11 wide) 14 x) 11 y) 11 diff) 11 (alu.plus (w 10) diff)

def location (alu : Alu) (w : Registers) :=
  let t := put w 16 (alu.plus (w 16) (w 14))
  let t := put t 12 (alu.addWord (t 12) (t 17))
  let t := put t 14 (alu.ltU (t 12) (t 5))
  let t := put t 14 (alu.plus (t 14) (2^64-1))
  let t := put t 14 (alu.mask (t 14) (t 5))
  let t := put t 14 (alu.subWord (t 12) (t 14))
  let t := put t 12 (alu.mul (t 14) (t 10))
  let t := put t 12 (alu.left (t 12) 32)
  let t := put t 12 (alu.right (t 12) 32)
  put t 12 (alu.plus (t 16) (t 12))

def side (alu : Alu) (w : Registers) :=
  let x := alu.left (w 14) 32
  let y := alu.right x 31
  put (put (put w 14 x) 14 y) 14 (alu.plus (w 15) y)

def pair (alu : Alu) (w : Registers) (hi lo : Nat) :=
  let x := alu.left hi 8
  let t := put (put (put w 10 hi) 11 lo) 10 x
  put (put t 10 (alu.join x lo)) 12 (alu.plus (w 12) 2)

structure Lookup (code : List Insn) (helper : Nat) : Prop where
  pool : ∀ op w, runSegment code op 2 helper w =
    .read 4 (op.plus (w 10) 1540) fun n =>
      let t := put w 14 (op.signed 32 n)
      if t 11 ≥ t 14 then .tail (address (helper+33)) t else .tail (address (helper+2)) t
  bank : ∀ op w, runSegment code op 7 (helper+2) w =
    let t := rowRegs op w
    .read 4 (op.plus (t 11) 12) fun n =>
      let u := put t 14 n
      if u 12 ≥ u 14 then .tail (address (helper+33)) u else .tail (address (helper+9)) u
  offsets : ∀ op w, runSegment code op 4 (helper+9) w =
    let t := put w 12 (op.xor (w 12) (2^64-1))
    .read 8 (op.plus (w 10) 1560) fun lengths =>
    .read 8 (op.plus (w 10) 1584) fun arena =>
      .tail (address (helper+13)) (put (put (put t 15 lengths) 16 arena) 12 (op.plus (t 14) (t 12)))
  fields : ∀ op w, runSegment code op 4 (helper+13) w =
    .read 4 (op.plus (w 11) 0) fun offset =>
    .read 4 (op.plus (w 11) 8) fun first =>
    .read 4 (op.plus (w 11) 4) fun capacity =>
    .read 4 (op.plus (w 11) 20) fun stride =>
      .tail (address (helper+17)) (put (put (put (put w 14 offset) 17 (op.signed 32 first))
        5 (op.signed 32 capacity)) 10 stride)
  slot : ∀ op w, runSegment code op 11 (helper+17) w =
    let t := location op w
    if t 15 = 0 then .tail (address (helper+35)) t else .tail (address (helper+28)) t

structure Length (code : List Insn) (helper : Nat) : Prop where
  table : ∀ op w, runSegment code op 5 (helper+28) w =
    let t := side op w
    .read 2 (op.plus (t 14) 0) fun len =>
      .tail (address (helper+43)) (put t 10 len)
  fixed : ∀ op w, runSegment code op 3 (helper+35) w =
    .read 4 (op.plus (w 11) 16) fun width =>
      let t := put (put w 11 (op.signed 32 width)) 14 (op.addWord (w 10) 0)
      if t 14 = t 11 then .tail (address (helper+43)) t else .tail (address (helper+38)) t
  inlineSize : ∀ op w, runSegment code op 5 (helper+38) w =
    .read 1 (op.plus (w 12) 1) fun hi =>
    .read 1 (op.plus (w 12) 0) fun lo =>
      .tail (address (helper+43)) (pair op w hi lo)

structure Code (code : List Insn) (l : Site) (helper : Nat) : Prop extends
    Lookup code helper, Length code helper where
  setup : ∀ op w, runSegment code op 4 (l.start+62) w =
    .read 8 (op.plus (w 9) 344) fun pool =>
    .read 4 (op.plus (w 2) 44) fun bank =>
    .read 8 (op.plus (w 2) 32) fun age =>
      let t := put (put (put w 10 pool) 11 (op.signed 32 bank)) 12 age
      .tail (address (l.start+66)) (put t 13 (op.plus (w 2) 48))
  call : Replay.callTarget code (l.start+66) = some (address helper)
  room : address (l.start+68) < 2^64
  span : ∀ op w, runSegment code op 4 (helper+43) w =
    .write 8 (op.plus (w 13) 0) (w 12)
    (.write 8 (op.plus (w 13) 8) (w 10) <|
      dispatch code.length (jalrTarget (w 1) 0) (put w 10 (op.plus 0 1)) (runSegment code op 0))
  resume : ∀ w, runSegment code rv 1 (l.start+68) w =
    if w 10 ≠ 0 then .tail (address (l.start+79)) w else .tail (address (l.start+69)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch.Peek
