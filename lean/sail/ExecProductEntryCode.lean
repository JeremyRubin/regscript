import ExecProductFrame
import VerifierOperandReader

/-! The ordinary packed product takes the high destination from
  its low nibble. The accumulating form reads a separate byte
  before the balance test. Both debit paths join the first operand. -/
namespace RegScript.RV64.SailProof.ProductOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def Scratch (v : Registers) (a m : RAM) :=
  ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i

def destination (kind high : UInt8) := if kind = 12 then high.toNat else kind.toNat%16

def fee (kind : UInt8) := if kind = 12 then 2 else 1

def balancePC (product : Nat) (kind : UInt8) := if kind = 12 then product+26 else product+30

def initial (op : Alu) (w : Registers) :=
  let t := put (put w 8 (op.plus (w 13) 0)) 19 (op.plus (w 12) 0)
  let t := put (put t 18 (op.plus (w 11) 0)) 9 (op.plus (w 10) 0)
  put (put t 10 (op.mask (w 12) 15)) 11 (op.plus 0 12)

def highArgs (op : Alu) (w : Registers) :=
  put (put w 11 (op.plus (w 2) 15)) 10 (op.plus (w 18) 0)

def highStatus (op : Alu) (w : Registers) :=
  put (put w 11 (op.plus (w 10) 0)) 10 (op.plus 0 0)

def highValue (op : Alu) (w : Registers) (high : Nat) :=
  put (put w 11 high) 12 (op.plus 0 15)

def priced (op : Alu) (w : Registers) (cost left : Nat) :=
  put (put w 10 (op.plus 0 cost)) 11 left

def debited (op : Alu) (w : Registers) (spent : Nat) :=
  let t := put w 12 (op.signed 32 spent)
  put (put t 11 (op.subWord (w 11) (w 10))) 10 (op.plus (t 12) (w 10))

structure EntryCode (code : List Insn) (product byte : Nat) : Prop extends Layout code product where
  init : ∀ op w, runSegment code op 8 (product+8) w =
    let t := initial op w
    .write 1 (op.plus (w 2) 15) (op.byte (t 10)) <|
      if w 12 ≠ t 11 then .tail (address (product+30)) t else .tail (address (product+16)) t
  setup : ∀ op w, runSegment code op 4 (product+16) w =
    runSegment code op 2 (product+18) (highArgs op w)
  call : Replay.callTarget code (product+18) = some (address byte)
  status : ∀ op w, runSegment code op 3 (product+20) w =
    let t := highStatus op w
    if t 11 = 0 then .tail (address (product+200)) t else .tail (address (product+23)) t
  select : ∀ op w, runSegment code op 3 (product+23) w =
    .read 1 (op.plus (w 2) 15) fun high =>
      let t := highValue op w high
      if t 12 < high then .tail (address (product+200)) t else .tail (address (product+26)) t
  wide : ∀ op w, runSegment code op 3 (product+26) w =
    .read 4 (op.plus (w 9) 20) fun left =>
      let t := priced op w 2 left
      if left ≥ t 10 then .tail (address (product+33)) t else .tail (address (product+29)) t
  reject : ∀ w, runSegment code rv 1 (product+29) w = .tail (address (product+199)) w
  narrow : ∀ op w, runSegment code op 3 (product+30) w =
    .read 4 (op.plus (w 9) 20) fun left =>
      let t := priced op w 1 left
      if left < t 10 then .tail (address (product+199)) t else .tail (address (product+33)) t
  debit : ∀ op w, runSegment code op 5 (product+33) w =
    .read 4 (op.plus (w 9) 16) fun spent =>
      let t := debited op w spent
      .write 4 (op.plus (w 9) 16) (op.low (t 10)) <|
      .write 4 (op.plus (w 9) 20) (op.low (t 11)) <|
        .tail (address (product+38)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ProductOp
