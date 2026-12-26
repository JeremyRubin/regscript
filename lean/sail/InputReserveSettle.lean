import InputReserveAmount
import RegScript.RV.Verifier.Entry

/-! Settle against the initial block budget. Only the success path writes
  both the remaining block balance and the fourfold tick allowance. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 180000

open Verifier

namespace Reservation

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {w t r u : Registers}
  {pc fuel f src len total cost base : Nat} {bs : List UInt8} {v : Option Nat}

def charge (base : Nat) (m : RAM) (cost : Nat) :=
  storeLE (storeLE m 4 (base+76) (4000000-cost)) 4 (base+100) (4*cost)

def output (base : Nat) (m : RAM) : Option Nat → RAM
  | none => m
  | some cost => charge base m cost

def Returned (domain : Nat → Prop) (s : Cpu) (r : Registers) (m : RAM)
    (f base : Nat) (result : Option Nat) :=
  ∃ k t a, Preserved r t ∧ t 10 = result.isSome.toNat ∧
    Link.AtPC text domain s k (inputBase+180) t a ∧ Outside f (output base m result) a

theorem Frame.reject (h : Frame domain r f m a) (live : Active r w f)
    (hit : Link.AtPC text domain s fuel (48+26) w a) (link : r 1 = address (inputBase+180)) :
    Returned domain s r m f base none := by
  have next := hit.then_tail verifier_image (by decide) (frame_code.reject rv w)
  obtain ⟨t, same, zero, done⟩ := h.exit (live.set (by decide)) next link
  exact ⟨_, _, _, same, zero, done, h.same⟩

private theorem balance (small : cost ≤ 4000000) :
    rv.low (rv.subWord 4000000 cost) = 4000000-cost := by
  change sx 32 ((4000000+2^64-cost)%2^32) % 2^32 = 4000000-cost
  rw [show (4000000+2^64-cost)%2^32 = 4000000-cost by omega]
  rw [show sx 32 (4000000-cost) = 4000000-cost from if_pos (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

private theorem four (small : cost ≤ 4000000) :
    rv.low (rv.left cost 2) = 4*cost := by
  change ((cost <<< 2)%2^64)%2^32 = 4*cost
  rw [Nat.shiftLeft_eq]
  omega

theorem Frame.pay (h : Frame domain r f m a) (live : Active r w f)
    (hit : Link.AtPC text domain s fuel (48+119) w a) (link : r 1 = address (inputBase+180))
    (here : f+160 = base) (top : base+464 < 2^64)
    (budget : w 9 = base+76) (ticks : w 8 = base+100)
    (amount : w 10 = cost) (limit : w 12 = 4000000) (small : cost ≤ 4000000) :
    Returned domain s r m f base (some cost) := by
  let t := put (put (put w 12 (rv.subWord 4000000 cost)) 10 (rv.left cost 2)) 10 (rv.plus 0 1)
  have next : Link.AtPC text domain s (fuel+6) (48+27) t (charge base a cost) := by
    apply hit.then_segment verifier_image (k := 6) (by decide)
    have c : ChargeCode (loadLinked text 0) := charge_code
    rw [c.publish, amount, limit, budget, ticks,
      show rv.plus (base+76) 0 = base+76 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base+100) 0 = base+100 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.store (balance small) ?_
    refine Link.Reaches.store (four small) ?_
    exact Link.Reaches.tail _ _ _ _
  have post : Frame domain r f (charge base m cost) (charge base a cost) :=
    (h.store (by omega)).store (by omega)
  have saved : Active r t f := by
    unfold t
    iterate 3 refine Active.set ?_ (by decide)
    exact live
  obtain ⟨u, same, one, done⟩ := post.exit saved next link
  exact ⟨_, _, _, same, one, done, post.same⟩

end Reservation

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
