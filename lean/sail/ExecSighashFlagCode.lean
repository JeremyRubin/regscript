import ExecBaseByteCode

/-! The SIGHASH operand controls two independent choices. Bit 6 selects
  the site. The remaining bits select a flag literal or a register. -/
namespace RegScript.RV64.SailProof.BaseOp.Sighash

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def balanceRegs (op : Alu) (w : Registers) (left : Nat) :=
  put (put w 10 (op.signed 32 left)) 11 (op.plus 0 25)

def charged (op : Alu) (w : Registers) (spent operand : Nat) :=
  let t := put (put w 11 (op.signed 32 spent)) 12 operand
  let t := put (put t 10 (op.plus (w 10) (2^64-25))) 13 (op.plus 0 14)
  let t := put (put t 15 (op.plus (t 11) 25)) 14 (op.mask operand (2^64-65))
  let t := put t 11 (op.plus (t 14) (2^64-16))
  put t 11 (op.mask (t 11) 255)

def smallRegs (op : Alu) (w : Registers) :=
  put (put w 19 (op.mask (w 14) 255)) 10 (op.plus 0 4)

def largeRegs (op : Alu) (w : Registers) :=
  let t := put w 10 (op.plus (w 14) 127)
  put (put t 10 (op.mask (t 10) 255)) 11 (op.plus 0 2)

structure FlagCode (code : List Insn) (start source : Nat) : Prop where
  balance : ∀ op w, runSegment code op 3 (start+100) w =
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := balanceRegs op w left
      if t 10 < t 11 then .tail (address (start+334)) t else .tail (address (start+103)) t
  debit : ∀ op w, runSegment code op 11 (start+103) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
    .read 1 (op.plus (w 2) 16) fun operand =>
      let t := charged op w spent operand
      .write 4 (op.plus (w 8) 16) (op.low (t 15)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 10)) <|
        if t 13 < t 11 then .tail (address (start+124)) t else .tail (address (start+114)) t
  args : ∀ op w, runSegment code op 2 (start+114) w =
    .tail (address (start+116)) (put (put w 12 (op.plus (w 2) 536)) 10 (op.plus (w 8) 0))
  call : Replay.callTarget code (start+116) = some (address source)
  room : address (start+118) < 2^64
  status : ∀ w, runSegment code rv 1 (start+118) w =
    if w 10 = 0 then .tail (address (start+334)) w else .tail (address (start+119)) w
  size : ∀ op w, runSegment code op 3 (start+119) w =
    .read 8 (op.plus (w 2) 544) fun len =>
      let t := put (put w 10 len) 11 (op.plus 0 1)
      if len ≠ t 11 then .tail (address (start+334)) t else .tail (address (start+122)) t
  flag : ∀ op w, runSegment code op 2 (start+122) w =
    .read 8 (op.plus (w 2) 536) fun ptr =>
    .read 1 (op.plus ptr 0) fun value =>
      .tail (address (start+124)) (put (put w 10 ptr) 14 value)
  small : ∀ op w, runSegment code op 3 (start+124) w =
    let t := smallRegs op w
    if t 19 < t 10 then .tail (address (start+132)) t else .tail (address (start+127)) t
  large : ∀ op w, runSegment code op 4 (start+127) w =
    let t := largeRegs op w
    if t 11 < t 10 then .tail (address (start+334)) t else .tail (address (start+131)) t
  rebase : ∀ op w, runSegment code op 1 (start+131) w =
    .tail (address (start+132)) (put w 19 (op.plus (w 19) (2^64-125)))
  modifier : ∀ op w, runSegment code op 3 (start+132) w =
    .read 1 (op.plus (w 2) 16) fun operand =>
      let t := put (put w 10 operand) 10 (op.mask operand 64)
      if t 10 ≠ 0 then .tail (address (start+398)) t else .tail (address (start+135)) t
  defaultSite : ∀ op w, runSegment code op 2 (start+135) w =
    .tail (address (start+404)) (put w 12 (op.plus 0 (2^64-1)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.Sighash
