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

def priced (op : Alu) (w : Registers) :=
  let t := put (put w 12 (op.plus (w 21) 7)) 11 (op.left (w 10) 32)
  put (put t 12 (op.right (t 12) 3)) 11 (op.right (t 11) 32)

def charged (op : Alu) (w : Registers) (spent wire : Nat) :=
  let t := put (put w 13 (op.signed 32 spent)) 10 (op.subWord (w 10) (w 12))
  let t := put (put t 11 wire) 12 (op.plus (t 13) (w 12))
  put (put t 10 (op.plus (w 2) 64)) 12 (op.plus (w 21) 0)

structure DebitCode (code : List Insn) (start deque helper : Nat) : Prop where
  price : ∀ op w, runSegment code op 5 (start+253) w =
    let t := priced op w
    if t 11 ≥ t 12 then .tail (address (start+272)) t else .tail (address (start+258)) t
  pay : ∀ op w, runSegment code op 8 (start+272) w =
    .read 4 (op.plus (w 2) 80) fun spent =>
    .read 8 (op.plus (w 2) 424) fun wire =>
    .write 4 (op.plus (w 2) 80) (op.low (op.plus (op.signed 32 spent) (w 12))) <|
    .write 4 (op.plus (w 2) 84) (op.low (op.subWord (w 10) (w 12))) <|
    .tail (address (start+280)) (charged op w spent wire)
  enter : Replay.callTarget code (start+280) = some (address deque)
  short : ∀ op w, runSegment code op 1 (start+258) w =
    .read 8 (op.plus (w 2) 32) fun p => .tail (address (start+259)) (put w 10 p)
  finish : Replay.callTarget code (start+259) = some (address helper)
  reject : ∀ op w, runSegment code op 1 (start+261) w =
    .tail (address (start+262)) (put w 17 (op.plus 0 0))

theorem priced.cost (length : w 21 = len) (bound : len < 2^32) :
    priced rv w 12 = Compute.entry len := by
  change ((w 21+7) % 2^64) >>> 3 = (len+7)/8
  rw [length, Nat.mod_eq_of_lt (by omega : len+7 < 2^64), Nat.shiftRight_eq_div_pow]

theorem priced.balance (loaded : w 10 = rv.signed 32 ticks.toNat) :
    priced rv w 11 = ticks.toNat := by
  change ((w 10 <<< 32) % 2^64) >>> 32 = _
  rw [loaded, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  change (sx 32 ticks.toNat * 2^32) % 2^64 / 2^32 = _
  have := ticks.toNat_lt
  unfold sx
  split <;> omega

theorem Fixed.price (fixed : Fixed base caller w) : Fixed base caller (priced rv w) := by
  unfold priced
  iterate 4 refine Fixed.write ?_ _ _ (by decide)
  exact fixed

theorem DebitCode.test (code : DebitCode (loadLinked text 0) start deque helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+253) w m)
    (length : w 21 = len) (bound : len < 2^32) (loaded : w 10 = rv.signed 32 ticks.toNat) :
    if Compute.entry len ≤ ticks.toNat then
      Link.AtPC text domain s (fuel+5) (start+272) (priced rv w) m
    else Link.AtPC text domain s (fuel+5) (start+258) (priced rv w) m := by
  have step := code.price rv w
  dsimp only at step
  rw [priced.cost length bound, priced.balance loaded] at step
  split
  · rename_i enough
    rw [if_pos enough] at step
    exact hit.then_tail image (by decide) step
  rename_i short
  rw [if_neg short] at step
  exact hit.then_tail image (by decide) step

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
