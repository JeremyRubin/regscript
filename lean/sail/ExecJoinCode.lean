import ExecDigitsWrite
import ExecPolicyVerifyCharge
import WalkLoopCharge
import Link.Memory

/-! JOIN first measures the resolved spans, then charges for the
  concatenation. Its second loop skips empty spans and reloads both
  the length and the span count after each call to memcpy. -/
namespace RegScript.RV64.SailProof.BaseOp.Join

noncomputable section

def initSum (op : Alu) (w : Registers) :=
  let first := op.plus (w 2) 544
  let size := op.left (w 10) 4
  let t := put (put w 18 (op.plus 0 0)) 11 first
  put (put t 12 size) 12 (op.plus first size)

def addLength (op : Alu) (w : Registers) (n : Nat) :=
  put (put (put w 13 n) 11 (op.plus (w 11) 16)) 18 (op.plus n (w 18))

def balance (op : Alu) (w : Registers) (left : Nat) :=
  let t := put (put w 11 left) 12 (op.plus (w 18) 7)
  put t 12 (op.right (t 12) 3)

def debit (op : Alu) (w : Registers) (spent : Nat) :=
  let t := put (put w 13 (op.signed 32 spent)) 11 (op.subWord (w 11) (w 12))
  put t 12 (op.plus (t 13) (w 12))

def setup (op : Alu) (w : Registers) :=
  let t := put (put w 19 (op.plus 0 0)) 20 (op.plus 0 0)
  put (put t 21 (op.plus (w 2) 544)) 22 (op.plus (w 2) 16)

def advance (op : Alu) (w : Registers) :=
  let t := put (put w 20 (op.plus (w 11) (w 20))) 19 (op.plus (w 19) 1)
  put t 21 (op.plus (w 21) 16)

def output (op : Alu) (w : Registers) :=
  let t := put (put w 12 (op.plus (w 2) 16)) 10 (op.plus (w 8) 0)
  put (put t 11 (op.plus (w 9) 0)) 13 (op.plus (w 18) 0)

structure Code (code : List Insn) (start : Nat) : Prop where
  check : ∀ w, runSegment code rv 1 (start+83) w =
    if w 10 = 0 then .tail (address (start+826)) w else .tail (address (start+84)) w
  count : ∀ op w, runSegment code op 2 (start+84) w =
    .read 8 (op.plus (w 2) 1568) fun n =>
      if n = 0 then .tail (address (start+426)) (put w 10 n)
      else .tail (address (start+86)) (put w 10 n)
  first : ∀ op w, runSegment code op 4 (start+86) w =
    .tail (address (start+90)) (initSum op w)
  sum : ∀ op w, runSegment code op 4 (start+90) w =
    .read 8 (op.plus (w 11) 0) fun len =>
      let t := addLength op w len
      if t 11 ≠ t 12 then .tail (address (start+90)) t else .tail (address (start+94)) t
  limit : ∀ op w, runSegment code op 2 (start+94) w =
    let t := put w 11 (op.plus 0 520)
    if t 11 ≥ t 18 then .tail (address (start+427)) t else .tail (address (start+96)) t
  tooLong : ∀ w, runSegment code rv 1 (start+96) w = .tail (address (start+825)) w
  empty : ∀ op w, runSegment code op 1 (start+426) w =
    .tail (address (start+427)) (put w 18 (op.plus 0 0))
  fee : ∀ op w, runSegment code op 4 (start+427) w =
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := balance op w left
      if t 11 < t 12 then .tail (address (start+825)) t else .tail (address (start+431)) t
  pay : ∀ op w, runSegment code op 5 (start+431) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
      let t := debit op w spent
      .write 4 (op.plus (w 8) 16) (op.low (t 12)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 11)) <| .tail (address (start+436)) t
  test : ∀ w, runSegment code rv 1 (start+436) w =
    if w 10 = 0 then .tail (address (start+487)) w else .tail (address (start+437)) w
  beginCopy : ∀ op w, runSegment code op 5 (start+437) w =
    .tail (address (start+452)) (setup op w)
  copy : ∀ op w, runSegment code op 2 (start+442) w =
    .read 8 (op.plus (w 21) (2^64-8)) fun p =>
      .tail (address (start+444)) (put (put w 11 p) 10 (op.plus (w 22) (w 20)))
  memcpy : Replay.callTarget code (start+444) = some (address 49152)
  resume : ∀ op w, runSegment code op 2 (start+446) w =
    .read 8 (op.plus (w 21) 0) fun n =>
    .read 8 (op.plus (w 2) 1568) fun count =>
      .tail (address (start+448)) (put (put w 11 n) 10 count)
  next : ∀ op w, runSegment code op 4 (start+448) w =
    let t := advance op w
    if t 19 ≥ t 10 then .tail (address (start+487)) t else .tail (address (start+452)) t
  length : ∀ op w, runSegment code op 2 (start+452) w =
    .read 8 (op.plus (w 21) 0) fun n =>
      if n ≠ 0 then .tail (address (start+442)) (put w 12 n)
      else .tail (address (start+454)) (put w 12 n)
  skip : ∀ op w, runSegment code op 2 (start+454) w =
    .tail (address (start+448)) (put w 11 (op.plus 0 0))
  write : ∀ op w, runSegment code op 5 (start+487) w =
    .tail (address (start+515)) (output op w)
  zero : ∀ op w, runSegment code op 1 (start+825) w =
    .tail (address (start+826)) (put w 10 (op.plus 0 0))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.Join
