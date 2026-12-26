import WalkLoopFee

/-! From a parsed body to the frame push or the invalid return. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open CSource.Charge

structure Separate (v : Registers) (p len : Nat) : Prop where
  stack : v 10+28 ≤ base v ∨ v 2 ≤ v 10+16
  state : v 10+28 ≤ v 12 ∨ v 12+472 ≤ v 10+16
  bytes : v 10+28 ≤ p ∨ p+len ≤ v 10+16

variable {domain : Nat → Prop} {v w t : Registers} {pc p len start reader fuel : Nat}
  {m : RAM} {s : Cpu} {text : List Nat} {x : Prefix} {work : Work} {calls : UInt32}

theorem Body.paid (h : Body domain v pc p len x w m) (sep : Separate v p len) (work : Work) :
    Body domain v pc p len x w (receipt v m work) := by
  have := sep.stack
  have := sep.state
  have := sep.bytes
  have := h.frame.top
  have := h.frame.sp
  refine ⟨h.frame.keep (Restores.refl _) ?_, h.regs, h.limit, h.pos, h.width, h.fits,
    h.input.keep ?_, (read_same _ _ ?_).trans h.last⟩
  all_goals intros; exact receipt_outside _ _ _ _ (by omega)

theorem Body.write (h : Body domain v pc p len x w m) (i n : Nat)
    (allowed : i = 10 ∨ i = 13 ∨ i = 15 ∨ i = 16 ∨ i = 17) : Body domain v pc p len x (put w i n) m := by
  have frame := h.frame.write i n (by rcases allowed with rfl | rfl | rfl | rfl | rfl <;> decide)
  rcases allowed with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨frame, ⟨h.regs.machine, h.regs.scan, h.regs.reader⟩, h.limit, h.pos, h.width,
      h.fits, h.input, h.last⟩

def Admitted (text : List Nat) (domain : Nat → Prop) (s : Cpu) (start pc p len : Nat)
    (v : Registers) (x : Prefix) (m : RAM) :=
  ∃ cost t, Body domain v pc p len x t m ∧ t 10 = v 10 ∧ t 13 = v 11 ∧
    Link.AtPC text domain s cost (start+121) t m

theorem Fee.scan (fee : Fee (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+108) w m)
    (h : Body domain v pc p len x w m) (scan : v 11 ≠ 0) (fits : v 11 < 2^64) (machine : v 10 < 2^64) :
    Admitted text domain s start pc p len v x m := by
  have branch := fee.mode rv w
  dsimp only at branch
  rw [h.regs.machine, show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt machine,
    h.regs.scan, if_pos scan, show rv.plus (v 11) 0 = v 11 from Nat.mod_eq_of_lt fits] at branch
  exact ⟨_, _, (h.write 10 _ (by decide)).write 13 _ (by decide), rfl, rfl,
    hit.then_tail image (by decide) branch⟩

private theorem Fee.checked (fee : Fee (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+108) w m)
    (h : Body domain v pc p len x w m) (exec : v 11 = 0) (machine : v 10 < 2^64) :
    Link.AtPC text domain s (fuel+4)
      (if x.width.toNat = 0 then start+63 else start+112) (put (put w 10 (v 10)) 13 0) m := by
  have branch := fee.mode rv w
  dsimp only at branch
  rw [h.regs.machine, show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt machine,
    h.regs.scan, exec, if_neg (by decide), show rv.plus 0 0 = 0 by rfl] at branch
  have passed := hit.then_tail image (by decide) branch
  have check := fee.zero (put (put w 10 (v 10)) 13 0)
  rw [show put (put w 10 (v 10)) 13 0 11 = x.width.toNat from h.width] at check
  split
  · rename_i eq
    rw [if_pos eq] at check
    exact passed.then_tail image (by decide) check
  rename_i ne
  rw [if_neg ne] at check
  exact passed.then_tail image (by decide) check

private theorem Body.priced (h : Body domain v pc p len x w m) (remaining : Nat) :
    Body domain v pc p len x (WalkBatch.priced rv w remaining) m := by
  unfold WalkBatch.priced
  repeat first | exact h | refine Body.write ?_ _ _ (by decide)

private theorem Body.charged (h : Body domain v pc p len x w m) (spent : Nat) :
    Body domain v pc p len x (chargedBody rv w spent) m := by
  unfold chargedBody
  repeat first | exact h | refine Body.write ?_ _ _ (by decide)

def ChargeResult (text : List Nat) (domain : Nat → Prop) (s : Cpu) (start pc p len : Nat)
    (v : Registers) (x : Prefix) (m : RAM) (work : Work) : Option (Bool × Work) → Prop
  | none => False
  | some (false, next) => next = work ∧ Invalid text domain s v pc m
  | some (true, next) => Admitted text domain s start pc p len v x (receipt v m next)

theorem Fee.execute (fee : Fee (loadLinked text 0) start) (loop : LoopEntry text start reader)
    (hit : Link.AtPC text domain s fuel (start+108) w m)
    (h : Body domain v pc p len x w m) (exec : v 11 = 0) (machine : v 10 < 2^64)
    (meter : x.width.toNat ≠ 0 → Meter domain v m work calls)
    (sep : Separate v p len) (abi : SizeABI) :
    ChargeResult text domain s start pc p len v x m work (chargeRepeat abi x.width work) := by
  have checked := fee.checked loop.leaf.toImage hit h exec machine
  have live := (h.write 10 (v 10) (by decide)).write 13 0 (by decide)
  rw [charge]
  by_cases zero : x.width.toNat = 0
  · rw [if_pos zero] at checked
    rw [if_pos (.inl zero)]
    exact ⟨rfl, loop.reject checked live.frame⟩
  rw [if_neg zero] at checked
  have r := meter zero
  have next := fee.remaining (v := v) loop.leaf.toImage checked rfl live.width r
  have ready := live.priced work.remaining.toNat
  by_cases short : work.remaining.toNat < VM.units x.width.toNat
  · rw [if_pos short] at next
    rw [if_pos (.inr short)]
    exact ⟨rfl, loop.reject next ready.frame⟩
  rw [if_neg short] at next
  rw [if_neg (not_or.mpr ⟨zero, short⟩)]
  have price : units rv (put (put w 10 (v 10)) 13 0 11) = VM.units x.width.toNat := by
    rw [live.width, units_eq]
  have pay := fee.funded (v := v) (n := x.width) loop.leaf.toImage next rfl r
    rfl price (by omega) (by omega)
  exact ⟨_, _, ((ready.paid sep _).charged _), rfl, exec.symm, pay⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
