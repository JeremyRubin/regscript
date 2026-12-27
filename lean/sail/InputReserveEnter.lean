import InputReserveFrame

/-! Specialize the argument checks to a single live record on the
  verify_input stack, immediately above the reservation frame. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

namespace Reservation

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {w t r u : Registers}
  {pc fuel f src len total cost : Nat} {bs : List UInt8} {v : Option Nat}
variable {base : Nat}

structure One (r w : Registers) (f base : Nat) : Prop extends Active r w f, Constants f w where
  budget : w 9 = base+76
  ticks : w 8 = base+100
  count : w 18 = 1
  acc : w 20 = 0
  cutoff : w 26 = 4000001

theorem One.keep (h : One r w f base) (held : Held w t) : One r t f base := by
  refine ⟨h.toActive.keep held, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [held _ (by decide) (by decide) rfl]
  all_goals first | exact h.cut | exact h.sentinel | exact h.seven | exact h.limit |
    exact h.budget | exact h.ticks | exact h.count | exact h.acc | exact h.cutoff

private def placed (r : Registers) (f : Nat) :=
  put (put (put (put (put r 2 f) 9 (r 10)) 10 0) 8 (r 13)) 18 1

private theorem place
    (hit : Link.AtPC text domain s fuel (48+14) (put r 2 f) a)
    (args : ReserveCall r m base inputBase total src len) (top : base+464 < 2^64) :
    Link.AtPC text domain s (fuel+7) (48+22) (placed r f) a := by
  have := args.budget
  have := args.input
  have := args.output
  have check := frame_code.block rv (put r 2 f)
  rw [show rv.plus (put r 2 f 10) 0 = r 10 from Nat.mod_eq_of_lt (by omega : r 10 < 2^64)] at check
  dsimp only at check
  rw [if_neg (show put (put (put r 2 f) 9 (r 10)) 10 (rv.plus 0 0) 9 ≠ 0 from
    show r 10 ≠ 0 by omega)] at check
  have first := hit.then_tail verifier_image (by decide) check
  let t := put (put (put r 2 f) 9 (r 10)) 10 0
  have out := frame_code.out rv t
  rw [show t 13 = r 13 from rfl, if_neg (by omega),
    show rv.plus (r 13) 0 = r 13 from Nat.mod_eq_of_lt (by omega)] at out
  have second := first.then_tail verifier_image (by decide) out
  have input := frame_code.input rv (put t 8 (r 13))
  rw [show put t 8 (r 13) 11 = r 11 from rfl, show put t 8 (r 13) 12 = 1 from args.count,
    if_pos (by omega)] at input
  exact second.then_tail verifier_image (by decide) input

private def checked (r : Registers) (f : Nat) :=
  put (put (put (placed r f) 12 (rv.signed 32 4000000)) 10 0x3d1000) 10 4000000

theorem Frame.enter (h : Frame domain r f m a)
    (hit : Link.AtPC text domain s fuel (48+14) (put r 2 f) a)
    (args : ReserveCall r m base inputBase total src len) (top : base+464 < 2^64)
    (stack : Mapped domain 464 base) :
    ∃ w, Link.AtPC text domain s (fuel+22) (48+61) w a ∧ One r w f base ∧ w 21 = base+64 := by
  have := args.budget
  have := args.input
  have here : f+160 = base := h.stack.trans args.sp
  have atBudget := place hit args top
  have ready : Link.AtPC text domain s (fuel+11) (48+42) (checked r f) a := by
    apply atBudget.then_segment verifier_image (k := 4) (by decide)
    have c : FrameCode (loadLinked text 0) := frame_code
    rw [c.balance, show placed r f 9 = base+76 from args.budget,
      show rv.plus (base+76) 0 = base+76 from Nat.mod_eq_of_lt (by omega)]
    have remaining : readLE a 4 (base+76) = 4000000 :=
      (read_same _ _ fun i lo hi => h.same i (by omega)).trans args.remaining
    refine Link.Reaches.load (fun i lo hi => stack i (by omega) (by omega)) remaining ?_
    rw [show rv.plus 0x3d1000 (2^64-1792) = 4000000 by decide +kernel]
    dsimp only
    rw [if_pos (by decide +kernel)]
    exact Link.Reaches.tail _ _ _ _
  have nonzero := frame_code.empty rv (checked r f)
  rw [if_neg (show checked r f 18 ≠ 0 from show 1 ≠ 0 by decide)] at nonzero
  have first := ready.then_tail verifier_image (by decide) nonzero
  let w := initialized rv (checked r f)
  have active : Active r w f := by
    unfold w initialized checked placed
    iterate 16 refine Active.set ?_ (by decide)
    exact ⟨rfl, fun i _ ne _ => if_neg ne⟩
  have initLimit (op : Alu) : initialized op (checked r f) 25 = op.plus 0x3d1000 (2^64-1792) := rfl
  have initCut (op : Alu) : initialized op (checked r f) 26 = op.plus 0x3d1000 (2^64-1791) := rfl
  refine ⟨w, first.then_tail verifier_image (by decide) (frame_code.init rv _),
    ⟨active, rfl, rfl, rfl, (initLimit rv).trans (by decide +kernel), args.budget,
      args.output, rfl, rfl, (initCut rv).trans (by decide +kernel)⟩, ?_⟩
  change (r 11 + 8) % 2^64 = base+64
  omega

end Reservation

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
