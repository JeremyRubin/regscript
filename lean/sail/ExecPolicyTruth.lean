import ExecPolicyVerifyCode
import SourceBorrow
import RegScript.ReleaseWords

/-! Truth short-circuits at the first nonzero byte. The machine
  counts the remaining bytes after the byte being inspected. -/
namespace RegScript.RV64.SailProof.PolicyOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel source operand addr p len : Nat}
  {sel : UInt8} {bs : List UInt8}

theorem predecessor {n : Nat} (fits : n < 2^64) : rv.plus (n+1) (2^64-1) = n := by
  change (n+1+(2^64-1)) % 2^64 = n
  omega

private theorem nextFacts (op : Alu) (w : Registers) (x : Nat) :
    let r := nextRegs op (byteRegs op w x)
    Preserved w r ∧ r 13 = op.plus (w 12) 0 ∧ r 11 = op.plus (w 11) 1 ∧
      r 12 = op.plus (w 12) (2^64-1) ∧ r 10 = op.ltU 0 x := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  unfold nextRegs byteRegs
  iterate 5 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .refl _

theorem VerifyCode.scan {b : UInt8}
    (code : VerifyCode (loadLinked text 0) policy operand) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+159) w m)
    (value : SourceOp.Borrow domain m p (b::bs)) (cursor : w 11 = p)
    (limit : w 12 = bs.length) :
    ∃ n t, Preserved w t ∧ t 10 = (ReleaseWords.truth (b::bs)).toNat ∧
      Link.AtPC text domain s n (policy+166) t m := by
  induction bs generalizing w p fuel b with
  | _ =>
    have room := value.room
    rw [List.length_cons] at room
    let r := byteRegs rv w b.toNat
    have held : Preserved w r := (Preserved.put_reg w 14 b.toNat rfl).trans (.put_reg _ _ _ rfl)
    have step : Link.AtPC text domain s (fuel+3)
        (if b.toNat ≠ 0 then policy+166 else policy+162) r m := by
      apply hit.then_segment image (by decide)
      rw [code.byte,cursor,show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun k lo hi =>
        value.mapped k lo (by rw [List.length_cons]; omega)) (value.bytes 0 b rfl) ?_
      dsimp only
      split <;> exact Link.Reaches.tail _ _ _ _
    by_cases nonzero : b.toNat ≠ 0
    · rw [if_pos nonzero] at step
      have ne : b ≠ 0 := fun eq => nonzero (by rw [eq]; rfl)
      have bit : r 10 = 1 := if_pos (Nat.pos_of_ne_zero nonzero)
      exact ⟨_,_,held,by simp [ReleaseWords.truth,beq_eq_false_iff_ne.mpr ne,bit],step⟩
    rw [if_neg nonzero] at step
    obtain ⟨keep,count,ptr,rest,answer⟩ := nextFacts rv w b.toNat
    rw [show rv.plus (w 12) 0 = w 12 from Nat.mod_eq_of_lt (by omega),limit] at count
    have more := code.next rv (byteRegs rv w b.toNat)
    dsimp only at more
    rw [count] at more
    have zero : b = 0 := UInt8.toNat_inj.mp (Decidable.byContradiction nonzero)
    first
    | rw [if_neg (by simp)] at more
      exact ⟨_,_,keep, by rw [answer,zero]; rfl,step.then_tail image (by decide) more⟩
    | rename_i c cs ih
      rw [if_pos (by simp)] at more
      rw [List.length_cons] at room limit
      rw [cursor,show rv.plus p 1 = p+1 from Nat.mod_eq_of_lt (by omega)] at ptr
      rw [limit, predecessor (by omega)] at rest
      obtain ⟨n,t',same,bit,back⟩ := ih (step.then_tail image (by decide) more) value.tail ptr rest
      exact ⟨n,t',keep.trans same,by rw [zero]; exact bit,back⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp
