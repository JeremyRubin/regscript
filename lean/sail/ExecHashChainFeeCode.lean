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
  let src := op.plus (w 2) 176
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
  let t := put (put t 13 extra) 20 (op.plus (w 11) extra)
  put (put t 14 (op.plus 0 1024)) 10 (op.plus 0 0)

def chainBlocks (op : Alu) (w : Registers) :=
  let minus := op.addWord (w 21) (2^64-1)
  let spans := op.plus (w 12) 9
  let shifted := op.left (w 21) 32
  let padded := op.plus (w 20) 72
  let rounds := op.right shifted 32
  let blocks := op.right padded 6
  let t := put (put (put (put w 10 minus) 11 spans) 13 shifted) 14 padded
  let t := put (put (put t 13 rounds) 14 blocks) 13 (op.mul blocks rounds)
  put (put t 14 (op.ltU (w 21) minus)) 11 (op.right spans 3)

def chainPrice (op : Alu) (w : Registers) :=
  let mask := op.plus (w 14) (2^64-1)
  let extra := op.mask mask (w 10)
  let shifted := op.left extra 32
  let rounds := op.right shifted 32
  let subtotal := op.plus (w 11) (w 13)
  let parts := op.mul (w 12) rounds
  let padded := op.plus parts 7
  let units := op.right padded 3
  let fee := op.plus subtotal units
  let t := put (put (put (put w 14 mask) 10 extra) 10 shifted) 10 rounds
  let t := put (put (put t 11 subtotal) 10 parts) 10 padded
  put (put (put t 10 units) 10 fee) 10 (op.plus fee 1)

def chainDebit (op : Alu) (w : Registers) (spent : Nat) :=
  let t := put (put w 13 (op.signed 32 spent)) 11 (op.subWord (w 11) (w 10))
  put (put t 10 (op.plus (t 13) (w 10))) 13 (op.addWord (w 19) 0)

structure ChainFeeCode (code : List Insn) (start : Nat) : Prop where
  check : ReadCheck code (start+143) (start+354)
  count : ∀ op w, runSegment code op 4 (start+144) w =
    .read 8 (op.plus (w 2) 120) fun n =>
    .read 1 (op.plus (w 2) 88) fun packed =>
      let t := put (put (put w 12 n) 10 packed) 11 (op.plus 0 0)
      if n = 0 then .tail (address (start+157)) t else .tail (address (start+148)) t
  first : ∀ op w, runSegment code op 3 (start+148) w =
    .tail (address (start+151)) (chainInit op w)
  sum : ∀ op w, runSegment code op 4 (start+151) w =
    .read 8 (op.plus (w 13) 0) fun len =>
      let t := chainAdd op w len
      if t 13 ≠ w 14 then .tail (address (start+151)) t else .tail (address (start+155)) t
  limit : ∀ op w, runSegment code op 2 (start+155) w =
    let t := put w 13 (op.plus 0 62)
    if t 13 < w 12 then .tail (address (start+353)) t else .tail (address (start+157)) t
  shape : ∀ op w, runSegment code op 9 (start+157) w =
    let t := chainShape op w
    if t 14 < t 20 then .tail (address (start+354)) t else .tail (address (start+166)) t
  seed : ∀ op w, runSegment code op 2 (start+166) w =
    .read 8 (op.plus (w 2) 40) fun size =>
      let t := put w 14 size
      if size ≠ w 18 then .tail (address (start+354)) t else .tail (address (start+168)) t
  stop : ∀ op w, runSegment code op 2 (start+168) w =
    .read 1 (op.plus (w 2) 104) fun stop =>
      let t := put w 16 stop
      if stop < w 19 then .tail (address (start+353)) t else .tail (address (start+170)) t
  rounds : ∀ op w, runSegment code op 3 (start+170) w =
    .read 8 (op.plus (w 9) 352) fun pool =>
      let t := put (put w 10 pool) 21 (op.subWord (w 16) (w 19))
      if pool = 0 then .tail (address (start+307)) t else .tail (address (start+173)) t
  blocks : ∀ op w, runSegment code op 9 (start+173) w =
    .tail (address (start+182)) (chainBlocks op w)
  price : ∀ op w, runSegment code op 11 (start+182) w =
    .tail (address (start+322)) (chainPrice op w)
  balance : ∀ op w, runSegment code op 2 (start+322) w =
    .read 4 (op.plus (w 9) 20) fun left =>
      let t := put w 11 left
      if left < w 10 then .tail (address (start+353)) t else .tail (address (start+324)) t
  debit : ∀ op w, runSegment code op 7 (start+324) w =
    .read 4 (op.plus (w 9) 16) fun spent =>
      let t := chainDebit op w spent
      .write 4 (op.plus (w 9) 16) (op.low (t 10)) <|
      .write 4 (op.plus (w 9) 20) (op.low (t 11)) <|
        if w 16 ≠ t 13 then .tail (address (start+333)) t else .tail (address (start+331)) t
  empty : ∀ op w, runSegment code op 2 (start+331) w =
    .read 8 (op.plus (w 2) 32) fun ptr =>
      .tail (address (start+512)) (put w 12 ptr)

structure ChainArgs (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (n beginAt endAt width size total : Nat) : Prop extends Frame domain v w pc m where
  machine : w 9 = v 10
  dst : w 8 = v 13
  width : w 17 = width
  size : w 18 = size
  first : w 19 = beginAt
  stop : w 16 = endAt
  rounds : w 21 = endAt-beginAt
  total : w 20 = total
  count : beginAt ≠ endAt → w 12 = n

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
