import ExecBaseByteCode

/-! A packed flag uses rows 0, 1 and 2. The reader keeps the original
    selector in s4 and the last unpositioned selector in s5. -/
namespace RegScript.RV64.SailProof.BaseOp.Sighash

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def balanceRegs (op : Alu) (w : Registers) (left : Nat) :=
  put (put w 10 (op.signed 32 left)) 11 (op.plus 0 25)

def charged (op : Alu) (w : Registers) (spent operand : Nat) :=
  let t := put (put w 11 (op.signed 32 spent)) 12 (op.plus (w 10) (2^64-25))
  let t := put (put t 20 operand) 10 (op.plus 0 16)
  put t 11 (op.plus (t 11) 25)

def literalRegs (op : Alu) (w : Registers) :=
  let t := put (put w 10 (op.right (w 20) 2)) 11 (op.mask (w 20) 3)
  let t := put t 10 (op.left (t 10) 7)
  put t 11 (op.join (t 10) (t 11))

def smallRegs (op : Alu) (w : Registers) :=
  put (put w 19 (op.mask (w 11) 255)) 10 (op.plus 0 4)

def largeRegs (op : Alu) (w : Registers) :=
  let t := put w 10 (op.plus (w 11) 127)
  put (put t 10 (op.mask (t 10) 255)) 12 (op.plus 0 2)

structure FlagCode (code : List Insn) (start source : Nat) : Prop where
  balance : ∀ op w, runSegment code op 3 (start+87) w =
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := balanceRegs op w left
      if t 10 < t 11 then .tail (address (start+738)) t else .tail (address (start+90)) t
  debit : ∀ op w, runSegment code op 8 (start+90) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
    .read 1 (op.plus (w 2) 8) fun operand =>
      let t := charged op w spent operand
      .write 4 (op.plus (w 8) 16) (op.low (t 11)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 12)) <|
        if t 20 < t 10 then .tail (address (start+348)) t else .tail (address (start+98)) t
  register : ∀ op w, runSegment code op 2 (start+98) w =
    .tail (address (start+349)) (put w 21 (op.plus 0 31))
  threshold : ∀ op w, runSegment code op 1 (start+348) w =
    .tail (address (start+349)) (put w 21 (op.plus 0 7))
  select : ∀ w, runSegment code rv 1 (start+349) w =
    if w 20 < w 10 then .tail (address (start+362)) w else .tail (address (start+350)) w
  literal : ∀ op w, runSegment code op 4 (start+362) w =
    .tail (address (start+366)) (literalRegs op w)
  args : ∀ op w, runSegment code op 3 (start+350) w =
    let t := put w 11 (op.mask (w 20) 15)
    .tail (address (start+353)) (put (put t 12 (op.plus (w 2) 528)) 10 (op.plus (w 8) 0))
  call : Replay.callTarget code (start+353) = some (address source)
  room : address (start+355) < 2^64
  status : ∀ w, runSegment code rv 1 (start+355) w =
    if w 10 = 0 then .tail (address (start+738)) w else .tail (address (start+356)) w
  size : ∀ op w, runSegment code op 3 (start+356) w =
    .read 8 (op.plus (w 2) 536) fun len =>
      let t := put (put w 10 len) 11 (op.plus 0 1)
      if len ≠ t 11 then .tail (address (start+738)) t else .tail (address (start+359)) t
  flag : ∀ op w, runSegment code op 3 (start+359) w =
    .read 8 (op.plus (w 2) 528) fun ptr =>
    .read 1 (op.plus ptr 0) fun value =>
      .tail (address (start+366)) (put (put w 10 ptr) 11 value)
  small : ∀ op w, runSegment code op 3 (start+366) w =
    let t := smallRegs op w
    if t 19 < t 10 then .tail (address (start+374)) t else .tail (address (start+369)) t
  large : ∀ op w, runSegment code op 4 (start+369) w =
    let t := largeRegs op w
    if t 12 < t 10 then .tail (address (start+738)) t else .tail (address (start+373)) t
  rebase : ∀ op w, runSegment code op 1 (start+373) w =
    .tail (address (start+374)) (put w 19 (op.plus (w 19) (2^64-125)))
  modifier : ∀ w, runSegment code rv 1 (start+374) w =
    if w 21 ≥ w 20 then .tail (address (start+481)) w else .tail (address (start+375)) w
  defaultSite : ∀ op w, runSegment code op 1 (start+481) w =
    .tail (address (start+482)) (put w 12 (op.plus 0 (2^64-1)))


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.Sighash
