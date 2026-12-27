import InputDebit
import InputSetup

/-! A successful debit changes two uint32 fields and passes the
  machine, decoded pointer and byte count to run_deque_program. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w u caller : Registers} {pc base start fuel out : Nat} {ok : Bool}
variable {helper deque len wire p : Nat} {ticks : UInt32}

def debitRAM (m : RAM) (base len : Nat) (ticks : UInt32) : RAM :=
  storeLE (storeLE m 4 (base+96) (Compute.entry len)) 4 (base+100)
    (ticks.toNat - Compute.entry len)

def debitRegs (w : Registers) (start wire len : Nat) : Registers :=
  put (charged rv (priced rv w len) 0 wire len) 1 (address (start+209))

theorem Fixed.link (fixed : Fixed base caller w) (addr : Nat) :
    Fixed base caller (put w 1 addr) := by
  refine ⟨fixed.sp, ?_⟩
  intro i quiet ne free
  rw [put, if_neg (show i ≠ 1 by simp [slots] at free; omega)]
  exact fixed.held i quiet ne free

theorem Fixed.debit (fixed : Fixed base caller w) (start wire : Nat) :
    Fixed base caller (debitRegs w start wire len) := by
  apply Fixed.link
  unfold charged
  iterate 6 refine Fixed.write ?_ _ _ (by decide)
  exact fixed.price

theorem debitRegs.machine (fixed : Fixed base caller w) (stack : Stack domain base caller pc m)
    (start wire : Nat) : debitRegs w start wire len 10 = base+80 := by
  change (w 2+80) % 2^64 = _
  have := stack.top
  have := stack.room
  rw [fixed.sp, Nat.mod_eq_of_lt (by omega)]

private theorem remaining (enough : Compute.entry len ≤ ticks.toNat) :
    rv.low (rv.subWord (rv.signed 32 ticks.toNat) (Compute.entry len)) =
      ticks.toNat - Compute.entry len := by
  have := ticks.toNat_lt
  change sx 32 ((sx 32 ticks.toNat + 2^64 - Compute.entry len) % 2^32) % 2^32 = _
  unfold sx
  split <;> split <;> omega

theorem DebitCode.funded (code : DebitCode (loadLinked text 0) start deque helper)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+199) (priced rv w len) m)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (length : readLE m 8 (base+24) = len) (bound : len < 2^32) (loaded : w 10 = rv.signed 32 ticks.toNat)
    (spent : readLE m 4 (base+96) = 0) (program : readLE m 8 (base+432) = wire)
    (enough : Compute.entry len ≤ ticks.toNat) :
    Link.AtPC text domain s (fuel+10) deque (debitRegs w start wire len) (debitRAM m base len ticks) := by
  have := stack.top
  have := stack.room
  have := ticks.toNat_lt
  have first : Link.AtPC text domain s (fuel+8) (start+207) (charged rv (priced rv w len) 0 wire len)
      (debitRAM m base len ticks) := by
    have addr (i : Nat) (size : i ≤ 432) : rv.plus base i = base + i :=
      Nat.mod_eq_of_lt (by omega)
    apply hit.then_segment image (k := 8) (by decide)
    rw [code.pay, fixed.price.sp, addr 96 (by decide), addr 432 (by decide), addr 100 (by decide),
      addr 24 (by decide)]
    refine Link.Reaches.load (fun k lo hi => stack.mapped k (by omega) (by omega)) spent ?_
    refine Link.Reaches.load (fun k lo hi => stack.mapped k (by omega) (by omega)) program ?_
    have charge : rv.low (rv.plus (rv.signed 32 0) (priced rv w len 12)) = Compute.entry len := by
      rw [priced.cost bound]
      change (0 + Compute.entry len) % 2^64 % 2^32 = _
      omega
    have rest : rv.low (rv.subWord (priced rv w len 10) (priced rv w len 12)) =
        ticks.toNat - Compute.entry len := by
      rw [priced.cost bound, show priced rv w len 10 = rv.signed 32 ticks.toNat from loaded]
      exact remaining enough
    refine Link.Reaches.store charge (Link.Reaches.store rest ?_)
    refine Link.Reaches.load (fun k lo hi => stack.mapped k (by omega) (by omega)) (x := len) ?_
      (Link.Reaches.tail _ _ _ _)
    refine (read_same _ _ ?_).trans length
    intro k lo hi
    iterate 2 rw [store_outside _ _ _ _ _ (by omega)]
  exact first.then_tail image (by decide) (Replay.direct_call code.enter _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
