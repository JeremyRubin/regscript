import Link.Image
import Link.Effects

/-! The compiler inlines the same population count twice. The first
    computes the log from the sum, the second from the residual space.
    Their input, first temporary and result registers differ. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.LastWeight

noncomputable section

def spreadStep (op : Alu) (r : Registers) (d n : Nat) :=
  let high := op.shift (r d) n
  put (put r 7 high) d (op.join (r d) high)

def spread (op : Alu) (t : Registers) (src tmp d : Nat) :=
  let high := op.shift (t src) 1
  let a := put (put t tmp high) (if tmp = 6 then 7 else 6) 0x55555000
  let a := put (put a d (op.join (t src) high)) 6 (op.plus 0x55555000 0x555)
  let a := spreadStep op (spreadStep op a d 2) d 4
  spreadStep op (spreadStep op a d 8) d 16

def pairs (op : Alu) (t : Registers) (d : Nat) :=
  let inv := op.xor (t d) (2^64-1)
  let high := op.right inv 1
  let odd := op.mask high (t 6)
  let a := put (put (put t d inv) 7 high) 6 odd
  let mask := op.plus 0x33333000 0x333
  let pair := op.minus inv odd
  let a := put (put (put a 7 0x33333000) 7 mask) d pair
  let upper := op.right pair 2
  put (put (put a 6 (op.mask pair mask)) d upper) d (op.mask upper mask)

def pop (op : Alu) (t : Registers) (d : Nat) :=
  let quads := op.plus (t 6) (t d)
  let high := op.right quads 4
  let total := op.plus quads high
  let a := put (put (put (put t 7 0x0f0f1000) d quads) 6 high) d total
  let mask := op.plus 0x0f0f1000 (2^64-0xf1)
  let scale := op.plus 0x01010000 0x101
  let a := put (put (put a 6 0x01010000) 7 mask) 6 scale
  let bytes := op.mask total mask
  let prod := op.mul bytes scale
  let bits := op.shift prod 24
  let a := put (put (put a d bytes) d prod) d bits
  put (put a 6 (op.plus 0 32)) d (op.minus (op.plus 0 32) bits)

structure SpreadCode (code : List Insn) (pc src tmp d : Nat) : Prop where
  lo : ∀ op t, runSegment code op 12 pc t =
    .tail (address (pc+12)) (spread op t src tmp d)

structure LogCode (code : List Insn) (pc src tmp d : Nat) : Prop
    extends SpreadCode code pc src tmp d where
  mid : ∀ op t, runSegment code op 9 (pc+12) t =
    .tail (address (pc+21)) (pairs op t d)
  high : ∀ op t, runSegment code op 12 (pc+21) t =
    .tail (address (pc+33)) (pop op t d)

def residual (op : Alu) (r : Registers) :=
  let space := op.leftWord (r 5) (r 17)
  let left := op.subWord space (r 16)
  let prev := op.addWord left (2^64-1)
  let v := put (put (put r 5 space) 5 left) 16 prev
  put v 16 (op.mask left prev)

structure GuardCode (code : List Insn) (start : Nat) : Prop where
  log : ∀ op t, runSegment code op 3 (start+339) t =
    let r := put (put t 5 (op.plus 0 1)) 17 (op.plus 0 1)
    if r 5 ≥ t 16 then .tail (address (start+375)) r else .tail (address (start+342)) r
  test : ∀ op t, runSegment code op 6 (start+375) t =
    let r := residual op t
    .write 4 (op.plus (t 10) 8) (op.low (t 17))
      (if r 16 ≠ 0 then .tail (address (start+502)) r else .tail (address (start+381)) r)
  weight : ∀ op t, runSegment code op 2 (start+381) t =
    let r := put t 16 (op.plus 0 2)
    if t 5 ≥ r 16 then .tail (address (start+551)) r else .tail (address (start+383)) r
  single : ∀ op t, runSegment code op 2 (start+383) t =
    .tail (address (start+584)) (put t 5 (op.plus 0 1))

def locate (op : Alu) (t : Registers) :=
  let shift := op.left (t 5) 2
  let base := op.plus (t 2) 472
  put (put (put t 6 shift) 7 base) 6 (op.plus base shift)

def rank (op : Alu) (t : Registers) (ones : Nat) :=
  let weights := op.plus (t 2) 212
  put (put (put t 6 (op.signed 32 ones)) 7 weights) 15 (op.plus weights (t 15))

structure StoreCode (code : List Insn) (start : Nat) : Prop where
  slot : ∀ op t, runSegment code op 3 (start+584) t =
    .tail (address (start+587)) (locate op t)
  increment : ∀ op t, runSegment code op 3 (start+587) t =
    .read 4 (op.plus (t 6) 0) fun bin =>
      let next := op.plus (op.signed 32 bin) 1
      .write 4 (op.plus (t 6) 0) (op.low next)
        (.tail (address (start+590)) (put (put t 7 (op.signed 32 bin)) 7 next))
  check : ∀ op t, runSegment code op 5 (start+590) t =
    .read 4 (op.plus (t 2) 476) fun ones =>
      let r := rank op t ones
      .write 1 (op.plus (r 15) 0) (op.byte (t 5))
        (if r 6 < t 16 then .tail (address (start+502)) r else .tail (address (start+595)) r)
  parity : ∀ op t, runSegment code op 2 (start+595) t =
    let r := put t 15 (op.mask (t 6) 1)
    if r 15 ≠ 0 then .tail (address (start+502)) r else .tail (address (start+597)) r

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.LastWeight
