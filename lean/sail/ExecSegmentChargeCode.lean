import ExecSegmentFrame
import ExecPolicyVerifyCharge

/-! Segment decoding charges once for the number of selectors,
  then once for the number of parts produced by expanding them. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Live (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) (i n : Nat) :
    Prop extends Frame domain v w pc m where
  machine : w 8 = v 10
  dest : w 9 = v 13
  count : w 18 = v 14
  parts : w 19 = v 12
  reader : w 20 = v 11
  first : w 23 = v 12+8
  next : w 24 = v 12+24
  index : w 22 = i
  total : w 21 = n
  cutoff : w 25 = 2^64-65
  limit : w 26 = 64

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

def initLoop (op : Alu) (w : Registers) :=
  let t := put (put w 22 (op.plus 0 0)) 21 (op.plus 0 0)
  let t := put (put t 23 (op.plus (w 19) 8)) 24 (op.plus (w 19) 24)
  put (put t 25 (op.plus 0 (2^64-65))) 26 (op.plus 0 64)

def amount (op : Alu) (w : Registers) :=
  let price := op.plus (w 21) 7
  let word := op.left (w 10) 32
  let t := put (put w 11 price) 12 word
  put (put t 11 (op.right price 3)) 12 (op.right word 32)

structure ChargeCode (code : List Insn) (start : Nat) : Prop where
  cap : ∀ op w, runSegment code op 3 (start+13) w =
    let t := capped op w
    if t 11 < w 14 then .tail (address (start+127)) t else .tail (address (start+16)) t
  price : ∀ op w, runSegment code op 6 (start+16) w =
    .read 4 (op.plus (w 10) 20) fun left =>
      let t := balance op w left
      if t 10 < t 11 then .tail (address (start+127)) t else .tail (address (start+22)) t
  collect : ∀ op w, runSegment code op 8 (start+22) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
      let t := debit op (saveArgs op w) spent
      .write 4 (op.plus (w 8) 16) (op.low (t 11)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 10)) <|
        if w 18 = 0 then .tail (address (start+118)) t else .tail (address (start+30)) t
  beginLoop : ∀ op w, runSegment code op 7 (start+30) w =
    let t := initLoop op w
    .tail (address (start+40)) t
  empty : ∀ op w, runSegment code op 2 (start+118) w =
    .tail (address (start+121)) (put w 21 (op.plus 0 0))
  load : ∀ op w, runSegment code op 1 (start+120) w =
    .read 4 (op.plus (w 8) 20) fun remaining =>
      .tail (address (start+121)) (put w 10 (op.signed 32 remaining))
  report : ∀ op w, runSegment code op 6 (start+121) w =
    let t := amount op w
    .write 8 (op.plus (w 9) 0) (w 21) <|
      if t 12 ≥ t 11 then .tail (address (start+142)) t else .tail (address (start+127)) t
  pay : ∀ op w, runSegment code op 7 (start+142) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
      let t := debit op w spent
      .write 4 (op.plus (w 8) 16) (op.low (t 11)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 10)) <|
        .tail (address (start+128)) (put t 10 (op.plus 0 1))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
