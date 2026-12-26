import InputReserveSettle
import InputReserveParser

/-! The verifier passes one physical witness and one program to reserve.
  Connect every header outcome to the committed block and tick words. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 180000

open Verifier

namespace Reservation

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {w t r u : Registers}
  {pc fuel f src len total cost base : Nat} {bs : List UInt8} {v : Option Nat}

def reserveUnits (total : Nat) (bs : List UInt8) :=
  (RVReserve.amount (bs.map UInt8.toFin)).bind fun declared =>
    let cost := declared.getD (164+total)
    if cost ≤ 4000000 then some cost else none

private theorem settled_cost (p : Pending r w f base cost) : settled rv w 4000000 10 = cost := by
  change rv.mask (srai (rv.left (w 10) 63) 63) (w 20) = cost
  rw [p.flag, p.acc, show srai (rv.left 1 63) 63 = 2^64-1 by decide +kernel]
  change (2^64-1) &&& cost = cost
  rw [Nat.and_comm]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (by have := p.bound; omega)

theorem Pending.settle (p : Pending r w f base cost) (h : Frame domain r f m a)
    (hit : Link.AtPC text domain s fuel (48+125) w a)
    (args : ReserveCall r m base inputBase total src len)
    (top : base+464 < 2^64) (stack : Mapped domain 464 base) :
    Returned domain s r m f base (if cost ≤ 4000000 then some cost else none) := by
  have here : f+160 = base := h.stack.trans args.sp
  have step : Link.AtPC text domain s (fuel+5)
      (if 4000000 < cost then 48+26 else 48+130) (settled rv w 4000000) a := by
    apply hit.then_segment verifier_image (k := 5) (by decide)
    have c : ChargeCode (loadLinked text 0) := charge_code
    rw [c.settle, p.budget,
      show rv.plus (base+76) 0 = base+76 from Nat.mod_eq_of_lt (by omega)]
    have remaining : readLE a 4 (base+76) = 4000000 :=
      (read_same _ _ fun i lo hi => h.same i (by omega)).trans args.remaining
    refine Link.Reaches.load (fun i lo hi => stack i (by omega) (by omega)) remaining ?_
    dsimp only
    rw [settled_cost p, show settled rv w 4000000 12 = 4000000 from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  have live : Active r (settled rv w 4000000) f := by
    unfold settled
    iterate 4 refine Active.set ?_ (by decide)
    exact p.toActive
  split
  · rename_i small
    rw [if_neg (by omega)] at step
    exact h.pay live (step.then_tail verifier_image (by decide) (charge_code.pay rv _))
      args.link here top p.budget p.ticks (settled_cost p) rfl small
  rw [if_pos (by omega)] at step
  exact h.reject live step args.link

theorem run
    (hit : Link.AtPC text domain s fuel 48 r m)
    (args : ReserveCall r m base inputBase total src bs.length)
    (top : base+464 < 2^64) (stack : Mapped domain 464 base) (fits : ∀ i, r i < 2^64)
    (here : f+160 = base) (access : Access domain f src bs.length)
    (small : total ≤ 4000000) (within : bs.length ≤ total) (nonnull : src ≠ 0)
    (endPtr : src+bs.length ≤ 2^64) (byte : ∀ i x, bs[i]? = some x → readLE m 1 (src + i) = x.toNat) :
    Returned domain s r m f base (reserveUnits total bs) := by
  obtain ⟨a, frame, push⟩ := Frame.openCall hit (here.trans args.sp.symm) access.mapped fits
  obtain ⟨w, first, state, cursor⟩ := frame.enter push args top stack
  obtain ⟨t, loaded, live, size, ptr, length⟩ :=
    frame.load first state cursor args top stack small within nonnull
  have code (i : Nat) (x : UInt8) (atByte : bs[i]? = some x) : readLE a 1 (src + i) = x.toNat := by
    have := access.apart
    have : i < bs.length := (List.getElem?_eq_some_iff.mp atByte).choose
    exact (read_same _ _ fun k lo hi => frame.same k (by omega)).trans (byte i x atByte)
  obtain ⟨k, u, z, done, held, ch, val⟩ :=
    parse loaded access live.toConstants ptr length endPtr code
  have active := live.keep held
  have h := frame.keep ch
  unfold reserveUnits
  cases result : RVReserve.amount (bs.map UInt8.toFin) with
  | none =>
    rw [result] at done
    exact h.reject active.toActive done args.link
  | some v =>
    rw [result] at done
    obtain ⟨charge, cap⟩ := val v result
    obtain ⟨_, _, paid, pending⟩ := active.amount done
      ((held 19 (by decide) (by decide) rfl).trans size) small charge cap
    exact pending.settle h paid args top stack

end Reservation

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
