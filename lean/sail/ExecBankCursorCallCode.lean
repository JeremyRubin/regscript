import ExecBankAgeWordCode

/-! Read the two ULEB32 operands and resolve the inlined cursor
  update, including the final bank equality check. -/
namespace RegScript.RV64.SailProof.BankOp.Cursor

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def stepArgs (op : Alu) (w : Registers) :=
  put (put w 11 (op.plus (w 2) 28)) 10 (op.plus (w 18) 0)

def selectSlot (op : Alu) (w : Registers) (n : Nat) :=
  let t := put (put w 9 n) 11 (op.plus (w 13) (2^64-1))
  let t := put t 11 (op.shift (t 11) 1)
  put t 12 (op.plus (w 10) (t 11))

def deltaRegs (op : Alu) (w : Registers) (prev : Nat) :=
  let t := put (put w 13 prev) 14 (op.right (w 9) 1)
  let t := put t 9 (op.left (t 9) 63)
  let t := put t 9 (srai (t 9) 63)
  let t := put t 14 (op.xor (t 14) (t 9))
  put t 9 (op.plus (t 14) (t 13))

def rowRegs (op : Alu) (w : Registers) :=
  let t := put (put w 13 (op.left (w 12) 3)) 14 (op.left (w 12) 5)
  let t := put t 14 (op.minus (t 14) (t 13))
  put t 14 (op.plus (w 10) (t 14))

structure CallCode (code : List Insn) (start word : Nat) : Prop where
  selector : ∀ op w, runSegment code op 5 (start+297) w =
    .tail (address (start+302)) (Age.wordArgs op w)
  first : Replay.callTarget code (start+302) = some (address word)
  haveSelector : ∀ w, runSegment code rv 1 (start+304) w =
    if w 10 = 0 then .tail (address (start+71)) w else .tail (address (start+305)) w
  step : ∀ op w, runSegment code op 2 (start+305) w =
    .tail (address (start+307)) (stepArgs op w)
  second : Replay.callTarget code (start+307) = some (address word)
  haveStep : ∀ w, runSegment code rv 1 (start+309) w =
    if w 10 = 0 then .tail (address (start+71)) w else .tail (address (start+310)) w
  nonzero : ∀ op w, runSegment code op 2 (start+310) w =
    .read 4 (op.plus (w 2) 8) fun selector =>
      let t := put w 13 (op.signed 32 selector)
      if t 13 = 0 then .tail (address (start+71)) t else .tail (address (start+312)) t
  bound : ∀ op w, runSegment code op 4 (start+312) w =
    .read 8 (op.plus (w 22) 344) fun pool =>
    .read 4 (op.plus pool 1552) fun count =>
      let t := put (put w 10 pool) 11 (op.signed 32 count)
      let t := put t 11 (op.leftWord (t 11) 1)
      if t 11 < t 13 then .tail (address (start+71)) t else .tail (address (start+316)) t
  slot : ∀ op w, runSegment code op 7 (start+316) w =
    .read 4 (op.plus (w 2) 28) fun n =>
      let t := selectSlot op w n
      .read 1 (op.plus (t 12) 1592) fun id =>
        let u := put (put t 12 id) 13 (op.mask (t 13) 1)
        if u 13 = 0 then .tail (address (start+333)) u else .tail (address (start+323)) u
  relative : ∀ op w, runSegment code op 10 (start+323) w =
    .read 8 (op.plus (w 10) 1568) fun ages =>
      let t := put (put w 13 ages) 14 (op.left (w 11) 2)
      let t := put t 13 (op.plus ages (t 14))
      .read 4 (op.plus (t 13) 0) fun prev =>
        let u := deltaRegs op t prev
        if op.signedKey (u 9) < op.signedKey 0 then .tail (address (start+71)) u
        else .tail (address (start+333)) u
  limit : ∀ op w, runSegment code op 6 (start+333) w =
    let t := rowRegs op w
    .read 4 (op.plus (t 14) 12) fun count =>
      let u := put t 13 count
      if u 9 ≥ u 13 then .tail (address (start+71)) u else .tail (address (start+339)) u
  write : ∀ op w, runSegment code op 8 (start+339) w =
    .read 8 (op.plus (w 10) 1568) fun ages =>
      let t := put (put w 10 ages) 11 (op.left (w 11) 2)
      let t := put t 10 (op.plus ages (t 11))
      let u := Age.resume op t
      .write 4 (op.plus (t 10) 0) (op.low (w 9)) <|
        if u 20 ≠ u 12 then .tail (address (start+71)) u else .tail (address (start+347)) u
  finish : ∀ w, runSegment code rv 1 (start+347) w = .tail (address (start+36)) w
  branch : AgeBranch code start

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Cursor
