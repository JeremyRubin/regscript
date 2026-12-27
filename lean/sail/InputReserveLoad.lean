import InputReserveEnter

/-! Standalone admission bounds the true program length by the measured
  witness size. This discharges both the length and expansion guards. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

namespace Reservation

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {w t r u : Registers}
  {pc fuel f src len total cost : Nat} {bs : List UInt8} {v : Option Nat}
variable {base : Nat}

theorem Frame.load (h : Frame domain r f m a)
    (hit : Link.AtPC text domain s fuel (48+61) w a)
    (state : One r w f base) (cursor : w 21 = base+64)
    (args : ReserveCall r m base inputBase total src len) (top : base+464 < 2^64)
    (stack : Mapped domain 464 base)
    (small : total ≤ 4000000) (within : len ≤ total) (nonnull : src ≠ 0) :
    ∃ t, Link.AtPC text domain s (fuel+11) (48+72) t a ∧ One r t f base ∧
      t 19 = total ∧ t 11 = src ∧ t 12 = len := by
  have here : f+160 = base := h.stack.trans args.sp
  have mapped (n : Nat) (small : n ≤ 440) : Mapped domain 8 (base+n) :=
    fun k lo hi => stack k (by omega) (by omega)
  have load (n : Nat) : readLE a 8 (base+n) = readLE m 8 (base+n) :=
    read_same _ _ fun i lo hi => h.same i (by omega)
  have addr (n : Nat) (hi : n ≤ 432) : rv.plus (base+n) 0 = base+n :=
    Nat.mod_eq_of_lt (by omega)
  have c : FrameCode (loadLinked text 0) := frame_code
  let t := put w 19 total
  have step : Link.AtPC text domain s (fuel+2) (48+63) t a := by
    apply hit.then_segment verifier_image (k := 2) (by decide)
    rw [c.physical, cursor, show rv.plus (base+64) (2^64-8) = base+56 by
      change (_ + _) % 2^64 = _; omega]
    refine Link.Reaches.load (mapped 56 (by decide)) ((load 56).trans args.physical) ?_
    rw [state.limit, if_neg (by omega)]
    exact Link.Reaches.tail _ _ _ _
  let u := put t 12 (base+432)
  have next : Link.AtPC text domain s (fuel+4) (48+65) u a := by
    apply step.then_segment verifier_image (k := 2) (by decide)
    rw [c.program, show t 21 = base+64 from cursor, addr 64 (by decide)]
    refine Link.Reaches.load (mapped 64 (by decide)) ((load 64).trans args.program) ?_
    rw [if_neg (by omega)]
    exact Link.Reaches.tail _ _ _ _
  let x := put (put u 11 src) 10 0
  have ptr : Link.AtPC text domain s (fuel+7) (48+68) x a := by
    apply next.then_segment verifier_image (k := 3) (by decide)
    rw [c.data, show u 12 = base+432 from rfl, addr 432 (by decide)]
    refine Link.Reaches.load (mapped 432 (by decide)) ((load 432).trans args.data) ?_
    rw [if_neg nonnull]
    exact Link.Reaches.tail _ _ _ _
  let y := put x 12 len
  have bytes : Link.AtPC text domain s (fuel+9) (48+70) y a := by
    apply ptr.then_segment verifier_image (k := 2) (by decide)
    rw [c.length, show x 12 = base+432 from rfl,
      show rv.plus (base+432) 8 = base+440 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (mapped 440 (by decide)) ((load 440).trans args.length) ?_
    rw [show x 25 = 4000000 from state.limit, if_neg (by omega)]
    exact Link.Reaches.tail _ _ _ _
  have cap : rv.left total 4 = total * 16 := by
    change (total <<< 4) % 2^64 = total * 16
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have check := frame_code.expansion rv y
  rw [show y 19 = total from rfl, show y 12 = len from rfl, cap] at check
  dsimp only at check
  rw [if_neg (by omega)] at check
  refine ⟨_, bytes.then_tail verifier_image (by decide) check, ?_, rfl, rfl, rfl⟩
  have live : Active r (put y 13 (total*16)) f := by
    unfold y x u t
    iterate 6 refine Active.set ?_ (by decide)
    exact state.toActive
  exact ⟨live, state.cut, state.sentinel, state.seven, state.limit, state.budget,
    state.ticks, state.count, state.acc, state.cutoff⟩

end Reservation

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
