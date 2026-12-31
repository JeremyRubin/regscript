import ExecSegmentFrame
import ExecPolicyVerifyCharge

/-! Segment decoding charges once for the number of selectors,
  then once for the number of parts produced by expanding them. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- Clang specializes the loop when its count comes from the wire. -/
inductive Route where
  | list
  | counted
  | stream

def Route.form : Route → Form | .stream => .stream | _ => .plain

def Route.count : Route → Nat | .list => 18 | .counted => 20 | .stream => 19
def Route.parts : Route → Nat | .list => 19 | .counted => 18 | .stream => 18
def Route.reader : Route → Nat | .list => 20 | .counted => 19 | .stream => 20

structure Live (route : Route) (domain : Nat → Prop) (v w : Registers) (pc : Nat)
    (m : RAM) (i n : Nat) : Prop extends Frame route.form domain v w pc m where
  machine : w 8 = v 10
  dest : w 9 = v 13
  count : w route.count = v 14 - i
  parts : w route.parts = v 12
  reader : w route.reader = v 11
  total : readLE m 8 (route.form.base v+route.form.delta) = n

def capped (op : Alu) (w : Registers) :=
  put (put w 20 (op.plus (w 11) 0)) 11 (op.plus 0 64)

def balance (op : Alu) (w : Registers) (remaining : Nat) :=
  let t := put (put w 18 (op.plus (w 14) 0)) 8 (op.plus (w 10) 0)
  let t := put (put t 10 (op.signed 32 remaining)) 11 (op.plus (w 14) 7)
  put t 11 (op.shift (op.plus (w 14) 7) 3)

def debit (op : Alu) (w : Registers) (spent : Nat) :=
  let t := put w 12 (op.signed 32 spent)
  let t := put t 10 (op.subWord (w 10) (w 11))
  put t 11 (op.plus (op.signed 32 spent) (w 11))

def saveArgs (op : Alu) (w : Registers) :=
  put (put w 9 (op.plus (w 13) 0)) 19 (op.plus (w 12) 0)

def amount (op : Alu) (w : Registers) :=
  let price := op.plus (w 11) 7
  let word := op.left (w 10) 32
  let t := put (put w 12 price) 13 word
  put (put t 12 (op.right price 3)) 13 (op.right word 32)

def settle (op : Alu) (w : Registers) (spent : Nat) :=
  let t := put w 11 (op.signed 32 spent)
  let t := put t 10 (op.subWord (w 10) (w 12))
  put t 11 (op.plus (op.signed 32 spent) (w 12))

structure ListCode (code : List Insn) (start : Nat) : Prop where
  cap : ∀ op w, runSegment code op 3 (start+7) w =
    let t := capped op w
    if t 11 < w 14 then .tail (address (start+51)) t else .tail (address (start+10)) t
  price : ∀ op w, runSegment code op 6 (start+10) w =
    .read 4 (op.plus (w 10) 20) fun left =>
      let t := balance op w left
      if t 10 < t 11 then .tail (address (start+51)) t else .tail (address (start+16)) t
  args : ∀ op w, runSegment code op 2 (start+16) w =
    .tail (address (start+18)) (saveArgs op w)

structure ChargeCode (code : List Insn) (start : Nat) (route : Route) : Prop where
  collect : ∀ op w, runSegment code op 7 (start+18) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
      let t := debit op w spent
      .write 4 (op.plus (w 8) 16) (op.low (t 11)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 10)) <|
      .write 8 (op.plus (w 2) route.form.delta) 0 <|
        if w route.count = 0 then .tail (address (start+route.form.zero)) t else .tail (address (start+25)) t
  empty : ∀ op w, runSegment code op 1 (start+route.form.zero) w =
    .tail (address (start+route.form.report)) (put w 11 (op.plus 0 0))
  load : ∀ op w, runSegment code op 3 (start+41) w =
    .read 8 (op.plus (w 2) route.form.delta) fun used =>
    .read 4 (op.plus (w 8) 20) fun remaining =>
      .tail (address (start+route.form.report)) (put (put w 11 used) 10 (op.signed 32 remaining))
  report : ∀ op w, runSegment code op 6 (start+route.form.report) w =
    let t := amount op w
    .write 8 (op.plus (w 9) 0) (w 11) <|
      if t 13 ≥ t 12 then .tail (address (start+route.form.pay)) t else .tail (address (start+route.form.fail)) t
  pay : ∀ op w, runSegment code op 7 (start+route.form.pay) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
      let t := settle op w spent
      .write 4 (op.plus (w 8) 16) (op.low (t 11)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 10)) <|
        .tail (address (start+route.form.ret)) (put t 10 (op.plus 0 1))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
