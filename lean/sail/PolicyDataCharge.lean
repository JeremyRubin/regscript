import PolicyDataCode
import WalkLoopCharge

/-! Scalar JOIN, CONST and ARG share the span loads and the writer call.
  The loads preserve memory, including both budget words. -/
namespace RegScript.RV64.SailProof.PolicyOp.Move

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel source operand writer cell p len : Nat}
  {sel : UInt8} {bs : List UInt8} {work : Work}

theorem Code.loadSpan (code : Code (loadLinked text 0) policy operand writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+449) w m)
    (frame : Frame domain v w pc m) (ptr : readLE m 8 (base v+16) = p)
    (size : readLE m 8 (base v+24) = len) :
    Link.AtPC text domain s (fuel+3) (policy+756) (put (put w 12 p) 13 len) m := by
  have := frame.stack.top
  have := frame.stack.fits 2
  apply hit.then_segment image (by decide)
  rw [code.payload, frame.sp,
    show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) ptr
    (.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) size (.tail _ _ _ _))

structure Write (domain : Nat → Prop) (v t : Registers) (pc policy : Nat)
    (m : RAM) (p : Nat) (bs : List UInt8) : Prop extends Frame domain v t pc m where
  link : t 1 = address (policy+760)
  machine : t 10 = v 10
  dest : t 11 = v 13
  ptr : t 12 = p
  len : t 13 = bs.length
  value : SourceOp.Borrow domain m p bs

theorem Code.transfer (code : Code (loadLinked text 0) policy operand writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+756) w m)
    (frame : Frame domain v w pc m) (machine : w 8 = v 10) (dest : w 9 = v 13)
    (ptr : w 12 = p) (size : w 13 = bs.length) (value : SourceOp.Borrow domain m p bs) :
    ∃ t, Write domain v t pc policy m p bs ∧ Link.AtPC text domain s (fuel+4) writer t m := by
  have setup := code.write rv w
  rw [Replay.direct_call code.target] at setup
  let t := put (writeArgs rv w) 1 (address (policy+760))
  refine ⟨t, ⟨?_, rfl, ?_, ?_, ptr, size, value⟩, hit.then_tail image (by decide) setup⟩
  · unfold t writeArgs
    iterate 3 refine Frame.put ?_ _ _ (by decide)
    exact frame
  · change rv.plus (w 8) 0 = _
    rw [machine]; exact Nat.mod_eq_of_lt (frame.stack.fits _)
  change rv.plus (w 9) 0 = _
  rw [dest]; exact Nat.mod_eq_of_lt (frame.stack.fits _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Move
