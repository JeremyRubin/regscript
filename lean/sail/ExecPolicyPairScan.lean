import ExecPolicyPairScanCode
import ExecPolicyTruth

/-! Truth short-circuits at the first nonzero byte. The machine
  counts the remaining bytes after the byte being inspected. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel source first addr p len : Nat}
  {sel : UInt8} {bs : List UInt8}

theorem LeftCode.scan {loop stop one : Nat} {b : UInt8}
    (code : LeftCode (loadLinked text 0) loop stop one) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel loop w m)
    (value : SourceOp.Borrow domain m p (b::bs)) (cursor : w 12 = p)
    (limit : w 11 = (b::bs).length) :
    ∃ n t, Preserved w t ∧ t 10 = w 10 ∧ Link.AtPC text domain s n
      (if ReleaseWords.truth (b::bs) then one else stop) t m := by
  induction bs generalizing w p fuel b with
  | _ =>
    have room := value.room
    rw [List.length_cons] at room limit
    let r := put w 13 b.toNat
    have held : Preserved w r := .put_reg _ _ _ rfl
    have step : Link.AtPC text domain s (fuel+2) (if b.toNat ≠ 0 then one else loop+2) r m := by
      apply hit.then_segment image (by decide)
      rw [code.byte,cursor,show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun k lo hi =>
        value.mapped k lo (by rw [List.length_cons]; omega)) (value.bytes 0 b rfl) ?_
      dsimp only
      split <;> exact Link.Reaches.tail _ _ _ _
    by_cases nonzero : b.toNat ≠ 0
    · rw [if_pos nonzero] at step
      have ne : b ≠ 0 := fun eq => nonzero (by rw [eq]; rfl)
      exact ⟨_,_,held,rfl,by simpa [ReleaseWords.truth,beq_eq_false_iff_ne.mpr ne] using step⟩
    rw [if_neg nonzero] at step
    have facts (op : Alu) : let u := leftNext op r;
        Preserved w u ∧ u 10 = w 10 ∧ u 11 = op.plus (w 11) (2^64-1) ∧ u 12 = op.plus (w 12) 1 :=
      ⟨(held.trans (.put_reg _ _ _ rfl)).trans (.put_reg _ _ _ rfl),rfl,rfl,rfl⟩
    obtain ⟨keep,len,rest,ptr⟩ := facts rv
    rw [limit, predecessor (by omega)] at rest
    have more := code.next rv r
    dsimp only at more
    rw [rest] at more
    have zero : b = 0 := UInt8.toNat_inj.mp (Decidable.byContradiction nonzero)
    rw [zero]
    first
    | rw [if_neg (by simp)] at more
      exact ⟨_,_,keep,len,step.then_tail image (by decide) more⟩
    | rename_i c cs ih
      rw [if_pos (by simp)] at more
      rw [List.length_cons] at room
      rw [cursor,show rv.plus p 1 = p+1 from Nat.mod_eq_of_lt (by omega)] at ptr
      obtain ⟨n,t',same,size,back⟩ := ih (step.then_tail image (by decide) more) value.tail ptr rest
      exact ⟨n,t',keep.trans same,size.trans len,back⟩

private theorem nextFacts (op : Alu) (w : Registers) (x : Nat) :
    let r := rightNext op (rightByte op w x)
    Preserved w r ∧ r 13 = op.plus (w 10) 0 ∧ r 11 = op.plus (w 11) 1 ∧
      r 10 = op.plus (w 10) (2^64-1) ∧ r 12 = op.ltU 0 x := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  unfold rightNext rightByte
  iterate 5 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .refl _

theorem RightCode.scan {b : UInt8}
    (code : RightCode (loadLinked text 0) policy first) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (first+3) w m)
    (value : SourceOp.Borrow domain m p (b::bs)) (cursor : w 11 = p)
    (limit : w 10 = bs.length) :
    ∃ n t, Preserved w t ∧ t 12 = (ReleaseWords.truth (b::bs)).toNat ∧
      Link.AtPC text domain s n (policy+908) t m := by
  induction bs generalizing w p fuel b with
  | _ =>
    have room := value.room
    rw [List.length_cons] at room
    let r := rightByte rv w b.toNat
    have held : Preserved w r := (Preserved.put_reg w 14 b.toNat rfl).trans (.put_reg _ _ _ rfl)
    have step : Link.AtPC text domain s (fuel+3)
        (if b.toNat ≠ 0 then policy+908 else first+6) r m := by
      apply hit.then_segment image (by decide)
      rw [code.byte,cursor,show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun k lo hi =>
        value.mapped k lo (by rw [List.length_cons]; omega)) (value.bytes 0 b rfl) ?_
      dsimp only
      split <;> exact Link.Reaches.tail _ _ _ _
    by_cases nonzero : b.toNat ≠ 0
    · rw [if_pos nonzero] at step
      have ne : b ≠ 0 := fun eq => nonzero (by rw [eq]; rfl)
      have bit : r 12 = 1 := if_pos (Nat.pos_of_ne_zero nonzero)
      exact ⟨_,_,held,by simp [ReleaseWords.truth,beq_eq_false_iff_ne.mpr ne,bit],step⟩
    rw [if_neg nonzero] at step
    obtain ⟨keep,count,ptr,rest,answer⟩ := nextFacts rv w b.toNat
    rw [show rv.plus (w 10) 0 = w 10 from Nat.mod_eq_of_lt (by omega),limit] at count
    have more := code.next rv (rightByte rv w b.toNat)
    dsimp only at more
    rw [count] at more
    have zero : b = 0 := UInt8.toNat_inj.mp (Decidable.byContradiction nonzero)
    first
    | rw [if_neg (by simp)] at more
      have endScan := step.then_tail image (by decide) more
      exact ⟨_,_,keep, by rw [answer,zero]; rfl,endScan.then_tail image (by decide) (code.done _)⟩
    | rename_i c cs ih
      rw [if_pos (by simp)] at more
      rw [List.length_cons] at room limit
      rw [cursor,show rv.plus p 1 = p+1 from Nat.mod_eq_of_lt (by omega)] at ptr
      rw [limit, predecessor (by omega)] at rest
      obtain ⟨n,t',same,bit,back⟩ := ih (step.then_tail image (by decide) more) value.tail ptr rest
      exact ⟨n,t',keep.trans same,by rw [zero]; exact bit,back⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair
