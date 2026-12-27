import InputResume
import RegScript.Compute

/-! The pooled and standalone register leaves share this program debit.
  Recover the unsigned balance before branching. Only the funded arm
  updates the receipt and enters run_deque_program. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w u caller : Registers} {pc base start fuel out : Nat} {ok : Bool}
variable {helper deque len wire p : Nat} {ticks : UInt32}

def priced (op : Alu) (w : Registers) (len : Nat) :=
  let t := put (put w 11 len) 11 (op.plus len 7)
  let t := put t 13 (op.left (w 10) 32)
  put (put t 12 (op.right (t 11) 3)) 13 (op.right (t 13) 32)

def charged (op : Alu) (w : Registers) (spent wire len : Nat) :=
  let t := put (put w 13 (op.signed 32 spent)) 10 (op.subWord (w 10) (w 12))
  let t := put (put t 11 wire) 12 (op.plus (t 13) (w 12))
  put (put t 10 (op.plus (w 2) 80)) 12 len

structure DebitCode (code : List Insn) (start deque helper : Nat) : Prop where
  price : ∀ op w, runSegment code op 6 (start+184) w =
    .read 8 (op.plus (w 2) 24) fun len =>
    let t := priced op w len
    if t 13 ≥ t 12 then .tail (address (start+199)) t else .tail (address (start+190)) t
  pay : ∀ op w, runSegment code op 8 (start+199) w =
    .read 4 (op.plus (w 2) 96) fun spent =>
    .read 8 (op.plus (w 2) 432) fun wire =>
    .write 4 (op.plus (w 2) 96) (op.low (op.plus (op.signed 32 spent) (w 12))) <|
    .write 4 (op.plus (w 2) 100) (op.low (op.subWord (w 10) (w 12))) <|
    .read 8 (op.plus (w 2) 24) fun len =>
    .tail (address (start+207)) (charged op w spent wire len)
  enter : Replay.callTarget code (start+207) = some (address deque)
  short : ∀ op w, runSegment code op 1 (start+190) w =
    .read 8 (op.plus (w 2) 48) fun p => .tail (address (start+191)) (put w 10 p)
  finish : Replay.callTarget code (start+191) = some (address helper)
  reject : ∀ op w, runSegment code op 1 (start+193) w =
    .tail (address (start+194)) (put w 17 (op.plus 0 0))

theorem priced.cost (bound : len < 2^32) :
    priced rv w len 12 = Compute.entry len := by
  change ((len+7) % 2^64) >>> 3 = (len+7)/8
  rw [Nat.mod_eq_of_lt (by omega : len+7 < 2^64), Nat.shiftRight_eq_div_pow]

theorem priced.balance (loaded : w 10 = rv.signed 32 ticks.toNat) :
    priced rv w len 13 = ticks.toNat := by
  change ((w 10 <<< 32) % 2^64) >>> 32 = _
  rw [loaded, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  change (sx 32 ticks.toNat * 2^32) % 2^64 / 2^32 = _
  have := ticks.toNat_lt
  unfold sx
  split <;> omega

theorem Fixed.price (fixed : Fixed base caller w) : Fixed base caller (priced rv w len) := by
  unfold priced
  iterate 5 refine Fixed.write ?_ _ _ (by decide)
  exact fixed

theorem DebitCode.test (code : DebitCode (loadLinked text 0) start deque helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+184) w m)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (length : readLE m 8 (base+24) = len) (bound : len < 2^32) (loaded : w 10 = rv.signed 32 ticks.toNat) :
    Link.AtPC text domain s (fuel+6)
      (if Compute.entry len ≤ ticks.toNat then start+199 else start+190) (priced rv w len) m := by
  have := stack.room
  have := stack.top
  apply hit.then_segment image (by decide)
  rw [code.price, fixed.sp, show rv.plus base 24 = base+24 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => stack.mapped k (by omega) (by omega)) length ?_
  dsimp only
  rw [priced.cost bound, priced.balance loaded]
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
