import WalkPolicySwitch
import WalkPolicyPhysical

/-! Products skip five or two operands. Their physical width also
  counts the kind that the packed dispatcher has already consumed. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace PackedPolicy

structure Product (code : List Insn) (start : Nat) : Prop where
  scan : ∀ w, runSegment code rv 1 (start+415) w =
    if w 14 = 0 then .tail (address (start+451)) w else .tail (address (start+416)) w
  wide : ∀ op w, runSegment code op 2 (start+416) w =
    let t := put w 10 (op.plus 0 12)
    if w 12 = op.plus 0 12 then .tail (address (start+464)) t else .tail (address (start+418)) t
  five : ∀ op w, runSegment code op 1 (start+464) w =
    .tail (address (start+465)) (put w 12 (op.plus 0 5))
  two : ∀ op w, runSegment code op 2 (start+418) w =
    .tail (address (start+465)) (put w 12 (op.plus 0 2))
  args : ∀ op w, runSegment code op 2 (start+465) w =
    .tail (address (start+467)) (put (put w 10 (op.plus (w 11) 0)) 11 (op.plus (w 12) 0))

variable {domain : Nat → Prop} {v w : Registers} {pc p len start fuel : Nat}
  {s : Cpu} {text : List Nat} {a m : RAM} {b k : UInt8} {bs : List UInt8}
variable {take n : Nat}

theorem withKind (kind : UInt8) (out : OperandStep text domain s v pc p len m (Wire.fixed n bs)) :
    OperandStep text domain s v pc p len m (Wire.fixed (1+n) (kind::bs)) := by
  rw [fixed_span] at out ⊢
  rw [List.length_cons, Nat.add_comm 1, List.drop_succ_cons]
  split at out
  · rw [if_pos (by omega)]
    obtain ⟨z, same, result⟩ := out
    exact ⟨z, same, result⟩
  rw [if_neg (by omega)]
  exact out

private theorem Product.skip (code : Product (loadLinked text 0) start)
    (tail : TailTake text start take)
    (hit : Link.AtPC text domain s fuel (start+465) w a)
    (live : Frame domain v pc w a) (reader : w 11 = v 12) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len a bs) (away : Outside v a m)
    (count : w 12 = n) (small : n < 2^64) :
    OperandStep text domain s v pc p len m (Wire.fixed (1+n) (k::bs)) := by
  have step := hit.then_tail tail.leaf.toImage (by decide) (code.args rv w)
  have args := (live.write 10 (rv.plus (w 11) 0) (by decide)).write 11
    (rv.plus (w 12) 0) (by decide)
  have rd : rv.plus (w 11) 0 = v 12 := by rw [reader]; exact Nat.mod_eq_of_lt (h.fits 12)
  have span : rv.plus (w 12) 0 = n := by rw [count]; exact Nat.mod_eq_of_lt small
  exact withKind k (tail.run step args h input away rd span)

theorem Product.run (code : Product (loadLinked text 0) start)
    (tail : TailTake text start take) (atProduct : At text domain s v pc start b k a 415)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len a bs)
    (away : Outside v a m) (scan : v 11 ≠ 0) :
    OperandStep text domain s v pc p len m (Wire.fixed (ReleaseProduct.width k) (k::bs)) := by
  obtain ⟨_, w, live, _, hit⟩ := atProduct
  change Live domain v pc b k w a at live
  have mode := code.scan w
  rw [live.flag, if_neg scan] at mode
  have first := hit.then_tail tail.leaf.toImage (by decide) mode
  have test := code.wide rv w
  dsimp only at test
  rw [live.kind, show rv.plus 0 12 = 12 by rfl] at test
  have keep := live.set 10 12 (by decide)
  unfold ReleaseProduct.width
  by_cases wide : k = 12
  · rw [if_pos wide]
    rw [if_pos (show k.toNat = 12 by rw [wide]; rfl)] at test
    have step := first.then_tail tail.leaf.toImage (by decide) test
    exact code.skip tail (step.then_tail tail.leaf.toImage (by decide) (code.five rv _))
      (keep.toFrame.write 12 _ (by decide)) keep.rd h input away rfl (by decide)
  rw [if_neg wide]
  rw [if_neg (show k.toNat ≠ 12 from fun eq => wide (UInt8.toNat_inj.mp eq))] at test
  have step := first.then_tail tail.leaf.toImage (by decide) test
  exact code.skip tail (step.then_tail tail.leaf.toImage (by decide) (code.two rv _))
    (keep.toFrame.write 12 _ (by decide)) keep.rd h input away rfl (by decide)

end PackedPolicy

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
