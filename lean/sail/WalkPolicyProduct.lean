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

def skipArgs (op : Alu) (w : Registers) (n : Nat) :=
  put (put w 11 (op.plus 0 n)) 10 (op.plus (w 9) 0)

structure Product (code : List Insn) (start : Nat) : Prop where
  scan : ∀ w, runSegment code rv 1 (start+384) w =
    if w 8 = 0 then .tail (address (start+477)) w else .tail (address (start+385)) w
  wide : ∀ op w, runSegment code op 2 (start+385) w =
    let t := put w 11 (op.plus 0 12)
    if w 14 = op.plus 0 12 then .tail (address (start+603)) t else .tail (address (start+387)) t
  five : ∀ op w, runSegment code op 3 (start+603) w =
    .tail (address (start+542)) (skipArgs op w 5)
  two : ∀ op w, runSegment code op 3 (start+387) w =
    .tail (address (start+542)) (skipArgs op w 2)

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

theorem Product.run (code : Product (loadLinked text 0) start)
    (tail : TailTake text start take) (atProduct : At text domain s v pc start b k a 384)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len a bs)
    (away : Outside v a m) (scan : v 11 ≠ 0) :
    OperandStep text domain s v pc p len m (Wire.fixed (ReleaseProduct.width k) (k::bs)) := by
  obtain ⟨_, w, live, _, hit⟩ := atProduct
  have mode := code.scan w
  rw [live.flag, if_neg scan] at mode
  have first := hit.then_tail tail.leaf.toImage (by decide) mode
  have test := code.wide rv w
  dsimp only at test
  rw [live.kind, show rv.plus 0 12 = 12 by rfl] at test
  have keep := live.set 11 12 (by decide)
  have ready (n : Nat) : Frame domain v pc (skipArgs rv (put w 11 12) n) a :=
    (keep.toFrame.write 11 _ (by decide)).write 10 _ (by decide)
  have rd : rv.plus (w 9) 0 = v 12 := by rw [live.rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  unfold ReleaseProduct.width
  by_cases wide : k = 12
  · rw [if_pos wide]
    rw [if_pos (show k.toNat = 12 by rw [wide]; rfl)] at test
    have step := first.then_tail tail.leaf.toImage (by decide) test
    exact withKind k (tail.run (step.then_tail tail.leaf.toImage (by decide) (code.five rv _))
      (ready 5) h input away rd (rfl : rv.plus 0 5 = 5))
  rw [if_neg wide]
  rw [if_neg (show k.toNat ≠ 12 from fun eq => wide (UInt8.toNat_inj.mp eq))] at test
  have step := first.then_tail tail.leaf.toImage (by decide) test
  exact withKind k (tail.run (step.then_tail tail.leaf.toImage (by decide) (code.two rv _))
    (ready 2) h input away rd (rfl : rv.plus 0 2 = 2))

end PackedPolicy

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
