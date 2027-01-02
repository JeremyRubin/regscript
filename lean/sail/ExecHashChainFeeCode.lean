import ExecHashChainRead
import ExecSegmentDescriptors
import ExecPolicyVerifyCharge
import RegScript.Compute

/-! CHAIN measures the prefix before validating the seed and interval.
  The packed reader charges setup even for an empty interval. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def chainInit (op : Alu) (w : Registers) :=
  let src := op.plus (w 2) 208
  let span := op.left (w 12) 4
  put (put (put w 13 src) 14 span) 14 (op.plus src span)

def chainAdd (op : Alu) (w : Registers) (len : Nat) :=
  put (put (put w 15 len) 13 (op.plus (w 13) 16)) 11 (op.plus len (w 11))

def chainShape (op : Alu) (w : Registers) :=
  let hi := op.right (w 10) 5
  let lo := op.mask (w 10) 31
  let width := op.plus hi 1
  let size := op.plus lo 1
  let extra := op.plus size width
  let t := put (put (put (put w 17 hi) 10 lo) 17 width) 18 size
  let t := put (put t 10 extra) 11 (op.plus (w 11) extra)
  put (put t 13 (op.plus 0 1024)) 10 (op.plus 0 0)

def chainBlocks (op : Alu) (w : Registers) :=
  let spans := op.plus (w 12) 9
  let padded := op.plus (w 11) 72
  let pred := op.addWord (w 20) (2^64-1)
  let mask := op.plus (op.ltU (w 20) pred) (2^64-1)
  let shifted := op.left (w 20) 32
  let t := put (put (put w 10 spans) 11 padded) 13 pred
  let t := put (put t 10 (op.right spans 3)) 14 (op.ltU (w 20) pred)
  let t := put (put (put t 14 mask) 13 (op.mask mask pred)) 14 shifted
  put (put t 21 (op.right padded 6)) 14 (op.right shifted 32)

def chainPrice (op : Alu) (w : Registers) (left : Nat) :=
  let blocks := op.mul (w 21) (w 14)
  let subtotal := op.plus (w 10) blocks
  let shifted := op.left (w 13) 32
  let rounds := op.right shifted 32
  let parts := op.mul (w 12) rounds
  let padded := op.plus parts 7
  let units := op.right padded 3
  let fee := op.plus subtotal units
  let t := put (put (put w 11 blocks) 11 subtotal) 13 shifted
  let t := put (put (put t 13 rounds) 10 parts) 13 padded
  put (put (put (put t 10 left) 13 units) 11 fee) 11 (op.plus fee 1)

def chainDebit (op : Alu) (w : Registers) (spent : Nat) :=
  let t := put (put w 13 (op.signed 32 spent)) 10 (op.subWord (w 10) (w 11))
  put (put t 11 (op.plus (t 13) (w 11))) 13 (op.addWord (w 19) 0)

structure ChainFeeCode (code : List Insn) (start : Nat) : Prop where
  check : ReadCheck code (start+302) (start+401)
  count : ∀ op w, runSegment code op 4 (start+303) w =
    .read 8 (op.plus (w 2) 144) fun n =>
    .read 1 (op.plus (w 2) 112) fun packed =>
      let t := put (put (put w 12 n) 10 packed) 11 (op.plus 0 0)
      if n = 0 then .tail (address (start+316)) t else .tail (address (start+307)) t
  first : ∀ op w, runSegment code op 3 (start+307) w =
    .tail (address (start+310)) (chainInit op w)
  sum : ∀ op w, runSegment code op 4 (start+310) w =
    .read 8 (op.plus (w 13) 0) fun len =>
      let t := chainAdd op w len
      if t 13 ≠ w 14 then .tail (address (start+310)) t else .tail (address (start+314)) t
  limit : ∀ op w, runSegment code op 2 (start+314) w =
    let t := put w 13 (op.plus 0 62)
    if t 13 < w 12 then .tail (address (start+400)) t else .tail (address (start+316)) t
  shape : ∀ op w, runSegment code op 9 (start+316) w =
    let t := chainShape op w
    if t 13 < t 11 then .tail (address (start+401)) t else .tail (address (start+325)) t
  seed : ∀ op w, runSegment code op 2 (start+325) w =
    .read 8 (op.plus (w 2) 64) fun size =>
      let t := put w 13 size
      if size ≠ w 18 then .tail (address (start+401)) t else .tail (address (start+327)) t
  stop : ∀ op w, runSegment code op 2 (start+327) w =
    .read 1 (op.plus (w 2) 128) fun stop =>
      let t := put w 16 stop
      if stop < w 19 then .tail (address (start+400)) t else .tail (address (start+329)) t
  rounds : ∀ op w, runSegment code op 1 (start+329) w =
    .tail (address (start+330)) (put w 20 (op.subWord (w 16) (w 19)))
  blocks : ∀ op w, runSegment code op 10 (start+330) w =
    .tail (address (start+340)) (chainBlocks op w)
  price : ∀ op w, runSegment code op 10 (start+340) w =
    .read 4 (op.plus (w 9) 20) fun left =>
      .tail (address (start+350)) (chainPrice op w left)
  balance : ∀ w, runSegment code rv 1 (start+350) w =
    if w 10 < w 11 then .tail (address (start+400)) w else .tail (address (start+351)) w
  debit : ∀ op w, runSegment code op 7 (start+351) w =
    .read 4 (op.plus (w 9) 16) fun spent =>
      let t := chainDebit op w spent
      .write 4 (op.plus (w 9) 16) (op.low (t 11)) <|
      .write 4 (op.plus (w 9) 20) (op.low (t 10)) <|
        if w 16 ≠ t 13 then .tail (address (start+416)) t else .tail (address (start+358)) t
  empty : ∀ op w, runSegment code op 2 (start+358) w =
    .read 8 (op.plus (w 2) 56) fun ptr =>
      .tail (address (start+531)) (put w 12 ptr)

structure ChainShape (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (n beginAt endAt width size total : Nat) : Prop extends Frame domain v w pc m where
  machine : w 9 = v 10
  dst : w 8 = v 13
  width : w 17 = width
  size : w 18 = size
  first : w 19 = beginAt
  stop : w 16 = endAt
  rounds : w 20 = endAt-beginAt
  total : w 11 = total
  count : beginAt ≠ endAt → w 12 = n

structure ChainArgs (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (n beginAt endAt width size total : Nat) : Prop extends Frame domain v w pc m where
  machine : w 9 = v 10
  dst : w 8 = v 13
  width : w 17 = width
  size : w 18 = size
  first : w 19 = beginAt
  stop : w 16 = endAt
  rounds : w 20 = endAt-beginAt
  blocks : w 21 = VM.blocks total
  count : beginAt ≠ endAt → w 12 = n

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
