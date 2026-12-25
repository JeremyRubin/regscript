import ExecBankAged
import ExecBankWrite
import ExecBankResidentCode
import SourceBankMemory

/-! Indexed READ checks the age before looking up a physical slot.
  It stages the value before testing the fuel and debits only on success. -/
namespace RegScript.RV64.SailProof.BankOp.Read

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def rowRegs (op : Alu) (w : Registers) :=
  let t := put w 15 (op.left (w 11) 3)
  let t := put t 11 (op.left (t 11) 5)
  let t := put t 11 (op.minus (t 11) (t 15))
  put t 11 (op.plus (t 14) (t 11))

def location (op : Alu) (w : Registers) :=
  let t := put w 14 (op.plus (w 14) (w 17))
  let t := put t 15 (op.addWord (t 15) (t 5))
  let t := put t 17 (op.ltU (t 15) (t 6))
  let t := put t 17 (op.plus (t 17) (2^64-1))
  let t := put t 17 (op.mask (t 17) (t 6))
  let t := put t 15 (op.subWord (t 15) (t 17))
  let t := put t 17 (op.mul (t 15) (t 12))
  let t := put t 17 (op.left (t 17) 32)
  let t := put t 17 (op.right (t 17) 32)
  put t 14 (op.plus (t 14) (t 17))

def side (op : Alu) (w : Registers) :=
  let t := put w 15 (op.left (w 15) 32)
  let t := put t 15 (op.right (t 15) 31)
  put t 15 (op.plus (t 16) (t 15))

def pair (op : Alu) (w : Registers) (hi lo : Nat) :=
  let t := put (put w 11 hi) 12 lo
  let t := put t 11 (op.left (t 11) 8)
  let t := put t 12 (op.join (t 11) (t 12))
  put t 14 (op.plus (t 14) 2)

structure Lookup (code : List Insn) (helper : Nat) : Prop where
  pool : ∀ op w, runSegment code op 3 helper w =
    .read 8 (op.plus (w 10) 352) fun addr =>
    .read 4 (op.plus addr 1540) fun n =>
      let t := put (put w 14 addr) 15 (op.signed 32 n)
      if t 11 ≥ t 15 then .tail (address (helper+47)) t else .tail (address (helper+3)) t
  bank : ∀ op w, runSegment code op 6 (helper+3) w =
    let t := rowRegs op w
    .read 4 (op.plus (t 11) 12) fun n =>
      let u := put t 15 n
      if u 12 ≥ u 15 then .tail (address (helper+47)) u else .tail (address (helper+9)) u
  offsets : ∀ op w, runSegment code op 4 (helper+9) w =
    let t := put w 12 (op.xor (w 12) (2^64-1))
    .read 8 (op.plus (w 14) 1560) fun lengths =>
    .read 8 (op.plus (w 14) 1584) fun arena =>
      .tail (address (helper+13)) (put (put (put t 16 lengths) 14 arena) 15 (op.plus (t 15) (t 12)))
  fields : ∀ op w, runSegment code op 4 (helper+13) w =
    .read 4 (op.plus (w 11) 0) fun offset =>
    .read 4 (op.plus (w 11) 8) fun first =>
    .read 4 (op.plus (w 11) 4) fun capacity =>
    .read 4 (op.plus (w 11) 20) fun stride =>
      .tail (address (helper+17)) (put (put (put (put w 17 offset) 5 (op.signed 32 first))
        6 (op.signed 32 capacity)) 12 stride)
  slot : ∀ op w, runSegment code op 11 (helper+17) w =
    let t := location op w
    if t 16 = 0 then .tail (address (helper+33)) t else .tail (address (helper+28)) t

structure Length (code : List Insn) (helper : Nat) : Prop where
  table : ∀ op w, runSegment code op 5 (helper+28) w =
    let t := side op w
    .read 2 (op.plus (t 15) 0) fun len =>
      .tail (address (helper+41)) (put t 12 len)
  fixed : ∀ op w, runSegment code op 3 (helper+33) w =
    .read 4 (op.plus (w 11) 16) fun width =>
      let t := put (put w 11 (op.signed 32 width)) 15 (op.addWord (w 12) 0)
      if t 15 = t 11 then .tail (address (helper+41)) t else .tail (address (helper+36)) t
  inlineSize : ∀ op w, runSegment code op 5 (helper+36) w =
    .read 1 (op.plus (w 14) 1) fun hi =>
    .read 1 (op.plus (w 14) 0) fun lo =>
      .tail (address (helper+41)) (pair op w hi lo)

structure Charge (code : List Insn) (helper : Nat) : Prop where
  test : ∀ op w, runSegment code op 6 (helper+41) w =
    .read 4 (op.plus (w 10) 20) fun left =>
      let t := put (put w 11 left) 15 (op.plus (w 12) 7)
      let t := put t 15 (op.right (t 15) 3)
      .write 8 (op.plus (t 13) 0) (t 14)
        (.write 8 (op.plus (t 13) 8) (t 12)
          (if t 11 ≥ t 15 then .tail (address (helper+49)) t else .tail (address (helper+47)) t))
  short : ∀ op w, runSegment code op 2 (helper+47) w =
    dispatch code.length (jalrTarget (w 1) 0) (put w 10 (op.plus 0 0)) (runSegment code op 0)
  pay : ∀ op w, runSegment code op 7 (helper+49) w =
    .read 4 (op.plus (w 10) 16) fun spent =>
      let t := put w 12 (op.signed 32 spent)
      let t := put t 11 (op.subWord (t 11) (t 15))
      let t := put t 12 (op.plus (t 12) (t 15))
      .write 4 (op.plus (t 10) 16) (op.low (t 12))
        (.write 4 (op.plus (t 10) 20) (op.low (t 11))
          (dispatch code.length (jalrTarget (t 1) 0) (put t 10 (op.plus 0 1)) (runSegment code op 0)))

structure Code (code : List Insn) (start helper : Nat) : Prop extends
    Lookup code helper, Length code helper, Charge code helper where
  setup : ∀ op w, runSegment code op 5 (start+36) w =
    let t := put w 8 (op.plus (w 13) 0)
    .read 8 (op.plus (w 2) 8) fun age =>
      let t := put (put t 12 age) 13 (op.plus (w 2) 16)
      let t := put t 18 (op.plus (w 10) 0)
      .tail (address (start+41)) (put t 11 (op.plus (w 9) 0))
  call : Replay.callTarget code (start+41) = some (address helper)
  check : ∀ w, runSegment code rv 1 (start+43) w =
    if w 10 = 0 then .tail (address (start+53)) w else .tail (address (start+44)) w
  write : ∀ op w, runSegment code op 5 (start+44) w =
    .read 8 (op.plus (w 2) 16) fun ptr =>
    .read 8 (op.plus (w 2) 24) fun len =>
      let t := put (put w 12 ptr) 13 len
      let t := put t 10 (op.plus (w 18) 0)
      .tail (address (start+228)) (put t 11 (op.plus (w 8) 0))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Read
