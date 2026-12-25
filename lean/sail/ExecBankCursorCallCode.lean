import ExecBankAged
import BatchWord

/-! Read the two ULEB32 operands, route the cursor call, then check
  that it returned the bank selected by this instruction. -/
namespace RegScript.RV64.SailProof.BankOp.Cursor

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def selectorArgs (op : Alu) (w : Registers) :=
  let t := put (put w 20 (op.plus (w 13) 0)) 21 (op.plus (w 10) 0)
  let t := put (put t 10 (op.plus (w 11) 0)) 11 (op.plus (w 2) 16)
  put t 18 (op.plus (t 10) 0)

def stepArgs (op : Alu) (w : Registers) :=
  put (put w 11 (op.plus (w 2) 36)) 10 (op.plus (w 18) 0)

def cursorArgs (op : Alu) (w : Registers) (pool selector n : Nat) :=
  let t := put (put (put w 10 pool) 11 (op.signed 32 selector)) 12 (op.signed 32 n)
  put (put t 13 (op.plus (w 2) 32)) 14 (op.plus (w 2) 8)

def complete (op : Alu) (w : Registers) (bound : Nat) :=
  let t := put w 11 (op.signed 32 bound)
  put (put t 10 (op.plus (w 21) 0)) 13 (op.plus (w 20) 0)

structure CallCode (code : List Insn) (start word cursor : Nat) : Prop where
  selector : ∀ op w, runSegment code op 5 (start+235) w =
    .tail (address (start+240)) (selectorArgs op w)
  first : Replay.callTarget code (start+240) = some (address word)
  haveSelector : ∀ w, runSegment code rv 1 (start+242) w =
    if w 10 = 0 then .tail (address (start+52)) w else .tail (address (start+243)) w
  step : ∀ op w, runSegment code op 2 (start+243) w =
    .tail (address (start+245)) (stepArgs op w)
  second : Replay.callTarget code (start+245) = some (address word)
  haveStep : ∀ w, runSegment code rv 1 (start+247) w =
    if w 10 = 0 then .tail (address (start+52)) w else .tail (address (start+248)) w
  setup : ∀ op w, runSegment code op 5 (start+248) w =
    .read 8 (op.plus (w 21) 352) fun pool =>
    .read 4 (op.plus (w 2) 16) fun selector =>
    .read 4 (op.plus (w 2) 36) fun n =>
      .tail (address (start+253)) (cursorArgs op w pool selector n)
  call : Replay.callTarget code (start+253) = some (address cursor)
  status : ∀ w, runSegment code rv 1 (start+255) w =
    if w 10 = 0 then .tail (address (start+52)) w else .tail (address (start+256)) w
  matchBank : ∀ op w, runSegment code op 4 (start+256) w =
    .read 4 (op.plus (w 2) 32) fun bound =>
      let t := complete op w bound
      if t 11 ≠ t 9 then .tail (address (start+52)) t else .tail (address (start+260)) t
  finish : ∀ w, runSegment code rv 1 (start+260) w = .tail (address (start+328)) w
  branch : AgeBranch code start

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Cursor
