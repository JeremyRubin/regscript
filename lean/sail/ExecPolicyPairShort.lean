import ExecPolicyPairScan

/-! AND and OR short-circuit after testing the left value. Both
    operand descriptors have already been resolved at this point. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc policy fuel i j putBool : Nat} {xs ys : Bytes}

private theorem nonzeroHead {b : UInt8} {bs : Bytes} (nz : b.toNat ≠ 0) :
    ReleaseWords.truth (b::bs) = true := by
  have ne : b ≠ 0 := fun eq => nz (by rw [eq]; rfl)
  simp [ReleaseWords.truth, beq_eq_false_iff_ne.mpr ne]

private theorem ShortCircuit.conjunction (code : ShortCircuit (loadLinked text 0) policy)
    (writer : Unary.Code (loadLinked text 0) policy putBool) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+126) w m)
    (active : Active domain v w pc m) (left : Span domain v m 16 i xs)
    (right : Span domain v m 576 j ys) (ptr : w 10 = i) (size : w 11 = xs.length) :
    Unary.AtPut text domain s v pc policy putBool m
      (ReleaseWords.truth xs && ReleaseWords.truth ys) := by
  have edge := code.andEmpty w
  cases xs with
  | nil =>
    rw [if_pos (show w 11 = 0 from size)] at edge
    have first := hit.then_tail image (by decide) edge
    have last := first.then_tail image (by decide) (code.zero rv w)
    exact writer.transfer image last (active.toFrame.put 12 _ (.inl rfl)) active.machine active.dest rfl
  | cons b bs =>
    rw [if_neg (by simp [size])] at edge
    have first := hit.then_tail image (by decide) edge
    let u := put w 12 b.toNat
    have room := left.value.room
    rw [List.length_cons] at room
    have byte : Link.AtPC text domain s (fuel+1+2)
        (if b.toNat ≠ 0 then policy+135 else policy+129) u m := by
      apply first.then_segment image (by decide)
      rw [code.andFirst, ptr, show rv.plus i 0 = i from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun k lo hi => left.value.mapped k lo (by rw [List.length_cons]; omega))
        (left.value.bytes 0 b rfl) ?_
      split <;> exact Link.Reaches.tail _ _ _ _
    have live : Active domain v u pc m := active.temp rfl
    by_cases nz : b.toNat ≠ 0
    · rw [if_pos nz] at byte
      rw [nonzeroHead nz, Bool.true_and]
      exact code.right writer image code.andRight byte live right
    rw [if_neg nz] at byte
    let r := put u 11 (rv.plus (w 10) (w 11))
    have start : Link.AtPC text domain s (fuel+1+2+1) (policy+130) r m :=
      byte.then_tail image (by decide) (code.andStart rv u)
    have limit : r 11 = i + (b::bs).length := by
      change rv.plus (w 10) (w 11) = _
      rw [ptr,size]; exact Nat.mod_eq_of_lt left.value.room
    obtain ⟨_,t,held,_,bit,back⟩ :=
      code.andLoop.run (.inr (.inl ⟨rfl,rfl,rfl⟩)) image start left.value ptr limit
    have frame : Active domain v r pc m := live.temp rfl
    have same := frame.keep held (a := m) (fun _ _ _ => rfl)
    have test := code.andTest t
    rw [show r 12 = 0 from Decidable.byContradiction nz] at bit
    by_cases zero : t 12 = 0
    · rw [if_pos zero] at test
      have no : ReleaseWords.truth (b::bs) = false := by rw [ReleaseWords.truth,(bit.mp zero).2]; rfl
      rw [no, Bool.false_and]
      exact writer.transfer image (back.then_tail image (by decide) test)
        same.toFrame same.machine same.dest zero
    rw [if_neg zero] at test
    have yes : ReleaseWords.truth (b::bs) = true := by
      have no : (b::bs).all (· == 0) = false :=
        Bool.eq_false_iff.mpr (fun all => zero (bit.mpr ⟨rfl,all⟩))
      rw [ReleaseWords.truth, no]; rfl
    rw [yes, Bool.true_and]
    exact code.right writer image code.andRight (back.then_tail image (by decide) test) same right

private theorem ShortCircuit.disjunction (code : ShortCircuit (loadLinked text 0) policy)
    (writer : Unary.Code (loadLinked text 0) policy putBool) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+574) w m)
    (active : Active domain v w pc m) (left : Span domain v m 16 i xs)
    (right : Span domain v m 576 j ys) (ptr : w 10 = i) (size : w 11 = xs.length) :
    Unary.AtPut text domain s v pc policy putBool m
      (ReleaseWords.truth xs || ReleaseWords.truth ys) := by
  have edge := code.orEmpty w
  cases xs with
  | nil =>
    rw [if_pos (show w 11 = 0 from size)] at edge
    exact code.right writer image code.orRight (hit.then_tail image (by decide) edge) active right
  | cons b bs =>
    rw [if_neg (by simp [size])] at edge
    have first := hit.then_tail image (by decide) edge
    let u := put (put w 13 b.toNat) 12 (rv.plus 0 1)
    have room := left.value.room
    rw [List.length_cons] at room
    have byte : Link.AtPC text domain s (fuel+1+3)
        (if b.toNat ≠ 0 then policy+1050 else policy+578) u m := by
      apply first.then_segment image (by decide)
      rw [code.orFirst, ptr, show rv.plus i 0 = i from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun k lo hi => left.value.mapped k lo (by rw [List.length_cons]; omega))
        (left.value.bytes 0 b rfl) ?_
      split <;> exact Link.Reaches.tail _ _ _ _
    have live : Active domain v u pc m := (active.temp rfl).temp rfl
    by_cases nz : b.toNat ≠ 0
    · rw [if_pos nz] at byte
      rw [nonzeroHead nz, Bool.true_or]
      exact writer.transfer image byte live.toFrame live.machine live.dest rfl
    rw [if_neg nz] at byte
    let r := put u 11 (rv.plus (w 10) (w 11))
    have start : Link.AtPC text domain s (fuel+1+3+1) (policy+579) r m :=
      byte.then_tail image (by decide) (code.orStart rv u)
    have limit : r 11 = i + (b::bs).length := by
      change rv.plus (w 10) (w 11) = _
      rw [ptr,size]; exact Nat.mod_eq_of_lt left.value.room
    obtain ⟨_,t,held,saved,bit,back⟩ :=
      code.orLoop.run (.inr (.inr ⟨rfl,rfl,rfl⟩)) image start left.value ptr limit
    have frame : Active domain v r pc m := live.temp rfl
    have same := frame.keep held (a := m) (fun _ _ _ => rfl)
    have test := code.orTest t
    rw [show r 13 = 0 from Decidable.byContradiction nz] at bit
    by_cases zero : t 13 = 0
    · rw [if_neg (fun ne => ne zero)] at test
      have no : ReleaseWords.truth (b::bs) = false := by rw [ReleaseWords.truth,(bit.mp zero).2]; rfl
      rw [no, Bool.false_or]
      exact code.right writer image code.orRight (back.then_tail image (by decide) test) same right
    rw [if_pos zero] at test
    have yes : ReleaseWords.truth (b::bs) = true := by
      have no : (b::bs).all (· == 0) = false :=
        Bool.eq_false_iff.mpr (fun all => zero (bit.mpr ⟨rfl,all⟩))
      rw [ReleaseWords.truth, no]; rfl
    rw [yes, Bool.true_or]
    exact writer.transfer image (back.then_tail image (by decide) test)
      same.toFrame same.machine same.dest (saved rfl)

theorem ShortCircuit.run (code : ShortCircuit (loadLinked text 0) policy)
    (writer : Unary.Code (loadLinked text 0) policy putBool) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (if v 12 = 8 then policy+126 else policy+574) w m)
    (active : Active domain v w pc m) (left : Span domain v m 16 i xs)
    (right : Span domain v m 576 j ys) (ptr : w 10 = i) (size : w 11 = xs.length) :
    Unary.AtPut text domain s v pc policy putBool m
      (if v 12 = 8 then ReleaseWords.truth xs && ReleaseWords.truth ys
       else ReleaseWords.truth xs || ReleaseWords.truth ys) := by
  by_cases kind : v 12 = 8
  · rw [if_pos kind] at hit ⊢
    exact code.conjunction writer image hit active left right ptr size
  rw [if_neg kind] at hit ⊢
  exact code.disjunction writer image hit active left right ptr size

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair
