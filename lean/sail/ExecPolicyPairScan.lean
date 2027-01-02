import ExecPolicyPairScanCode
import ExecPolicyUnary

/-! Both Boolean operators use the same right-hand truth test.
    A nonzero first byte skips the OR loop. The AND path jumps
    to the shared final instruction, while OR falls through. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc policy fuel first loop jumps j putBool : Nat} {ys : Bytes}

theorem ShortCircuit.right (code : ShortCircuit (loadLinked text 0) policy)
    (writer : Unary.Code (loadLinked text 0) policy putBool) (image : Link.Image text)
    (test : RightCode (loadLinked text 0) policy first loop jumps)
    (hit : Link.AtPC text domain s fuel first w m) (active : Active domain v w pc m)
    (right : Span domain v m 576 j ys) :
    Unary.AtPut text domain s v pc policy putBool m (ReleaseWords.truth ys) := by
  have := active.stack.top
  have := active.stack.fits 2
  let t := put w 12 ys.length
  have length : Link.AtPC text domain s (fuel+2)
      (if ys.length = 0 then policy+1039 else first+2) t m := by
    apply hit.then_segment image (by decide)
    rw [test.size, active.sp,
      show rv.plus (base v) 584 = base v+584 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => active.stack.mapped i (by omega) (by omega)) right.size ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  have current : Active domain v t pc m := active.temp rfl
  cases ys with
  | nil =>
    simp only [List.length_nil, ↓reduceIte] at length
    exact writer.transfer image length current.toFrame current.machine current.dest rfl
  | cons b bs =>
    rw [if_neg (by simp)] at length
    have room := right.value.room
    rw [List.length_cons] at room
    let u := put (put t 10 j) 11 b.toNat
    have byte : Link.AtPC text domain s (fuel+2+3)
        (if b.toNat = 0 then loop else policy+578) u m := by
      apply length.then_segment image (by decide)
      rw [test.first, current.sp,
        show rv.plus (base v) 576 = base v+576 from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun i lo hi => active.stack.mapped i (by omega) (by omega)) right.pointer ?_
      dsimp only
      rw [show rv.plus j 0 = j from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun k lo hi => right.value.mapped k lo (by rw [List.length_cons]; omega))
        (right.value.bytes 0 b rfl) ?_
      split <;> exact Link.Reaches.tail _ _ _ _
    have live : Active domain v u pc m := (current.temp rfl).temp rfl
    split at byte
    · rename_i zero
      let r := put u 12 (rv.plus j (b::bs).length)
      have start : Link.AtPC text domain s (fuel+2+3+1) (loop+1) r m :=
        byte.then_tail image (by decide) (test.init rv u)
      obtain ⟨_,t',held,_,bit,back⟩ := test.scan.run (.inl ⟨rfl,rfl,rfl⟩) image start right.value rfl
        (show rv.plus j (b::bs).length = _ from Nat.mod_eq_of_lt right.value.room)
      have frame : Active domain v r pc m := live.temp rfl
      have same := frame.keep held (a := m) (fun _ _ _ => rfl)
      have last := back.then_tail image (Nat.succ_pos jumps) (test.finish rv t')
      apply writer.transfer image last (same.toFrame.put 12 _ (.inl rfl)) same.machine same.dest
      change rv.ltU 0 (t' 11) = _
      rw [show r 11 = 0 from zero] at bit
      by_cases h : t' 11 = 0
      · rw [ReleaseWords.truth, ((bit.mp h).2),h]; rfl
      have no : (b::bs).all (· == 0) = false :=
        Bool.eq_false_iff.mpr (fun all => h (bit.mpr ⟨rfl,all⟩))
      rw [ReleaseWords.truth,no]
      exact if_pos (Nat.pos_of_ne_zero h)
    · rename_i ne
      have nz : b ≠ 0 := fun eq => ne (by rw [eq]; rfl)
      have last := byte.then_tail image (by decide) (code.one rv u)
      apply writer.transfer image last (live.toFrame.put 12 _ (.inl rfl)) live.machine live.dest
      simp [ReleaseWords.truth,beq_eq_false_iff_ne.mpr nz]
      rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair
