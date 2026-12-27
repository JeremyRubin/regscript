import PolicyDataCode
import WalkLoopCharge

/-! MOVE charges the resolved span before calling the writer. The budget
  test bounds the price even when the span has no static length bound. -/
namespace RegScript.RV64.SailProof.PolicyOp.Move

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel source operand writer cell p len : Nat}
  {sel : UInt8} {bs : List UInt8} {work : Work}

theorem Code.balance (code : Code (loadLinked text 0) policy operand writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+424) w m)
    (frame : Frame domain v w pc m) (machine : w 8 = v 10)
    (data : VerifyMachine domain v m work) (size : readLE m 8 (base v+24) = len)
    (amount : units rv len = VM.units len) :
    Link.AtPC text domain s (fuel+5)
      (if work.remaining.toNat < VM.units len then policy+854 else policy+429)
      (priced rv w len work.remaining.toNat) m := by
  have := frame.stack.top
  have := frame.stack.fits 2
  have := data.room
  apply hit.then_segment image (by decide)
  rw [code.cost, machine, frame.sp,
    show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => frame.stack.mapped k (by omega) (by omega)) size ?_
  refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.left ?_
  dsimp only
  rw [show priced rv w len work.remaining.toNat 10 = VM.units len from amount]
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem addPrice (x : UInt32) (small : len < 2^32) :
    rv.low (rv.plus (rv.signed 32 x.toNat) len) = (x+len.toUInt32).toNat := by
  have := x.toNat_lt
  have cast : len.toUInt32.toNat = len := UInt32.toNat_ofNat_of_lt' small
  simp only [rv, add, sx, UInt32.toNat_add, cast]
  split <;> omega

theorem Code.pay (code : Code (loadLinked text 0) policy operand writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+429) w m)
    (frame : Frame domain v w pc m) (machine : w 8 = v 10)
    (data : VerifyMachine domain v m work) (ptr : readLE m 8 (base v+16) = p)
    (balance : w 11 = work.remaining.toNat) (amount : w 10 = VM.units len)
    (enough : VM.units len ≤ work.remaining.toNat) :
    Link.AtPC text domain s (fuel+7) (policy+696)
      (paid rv w work.spent.toNat p) (receipt v m (bodyCost work (VM.units len))) := by
  have := frame.stack.top
  have := frame.stack.fits 2
  have := data.room
  apply hit.then_segment image (by decide)
  rw [code.debit, machine, frame.sp,
    show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.spent ?_
  refine Link.Reaches.load (fun k lo hi => frame.stack.mapped k (by omega) (by omega)) ptr ?_
  have fields (op : Alu) : paid op w work.spent.toNat p 10 =
      op.plus (op.signed 32 work.spent.toNat) (w 10) ∧
      paid op w work.spent.toNat p 11 = op.subWord (w 11) (w 10) := ⟨rfl, rfl⟩
  dsimp only
  rw [(fields rv).1, (fields rv).2, balance, amount]
  exact Link.Reaches.store (addPrice work.spent (Nat.lt_of_le_of_lt enough work.remaining.toNat_lt))
    (Link.Reaches.store (sub_units work.remaining enough) (Link.Reaches.tail _ _ _ _))

structure Write (domain : Nat → Prop) (v t : Registers) (pc policy : Nat)
    (m : RAM) (p : Nat) (bs : List UInt8) : Prop extends Frame domain v t pc m where
  link : t 1 = address (policy+700)
  machine : t 10 = v 10
  dest : t 11 = v 13
  ptr : t 12 = p
  len : t 13 = bs.length
  value : SourceOp.Borrow domain m p bs

theorem Code.transfer (code : Code (loadLinked text 0) policy operand writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+696) w m)
    (frame : Frame domain v w pc m) (machine : w 8 = v 10) (dest : w 9 = v 13)
    (ptr : w 12 = p) (size : w 13 = bs.length) (value : SourceOp.Borrow domain m p bs) :
    ∃ t, Write domain v t pc policy m p bs ∧ Link.AtPC text domain s (fuel+4) writer t m := by
  have setup := code.write rv w
  rw [Replay.direct_call code.target] at setup
  let t := put (writeArgs rv w) 1 (address (policy+700))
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
