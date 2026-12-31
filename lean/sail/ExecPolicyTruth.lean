import ExecPolicyVerifyCode
import SourceBorrow
import RegScript.ReleaseWords

/-! The end pointer is one past the last borrowed byte. The accumulator
    is zero exactly when all bytes read so far were zero. -/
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

theorem ScanCode.run {start acc tmp limit : Nat} {b : UInt8}
    (code : ScanCode (loadLinked text 0) start acc tmp limit)
    (regs : (acc = 11 ∧ tmp = 13 ∧ limit = 12) ∨ (acc = 12 ∧ tmp = 13 ∧ limit = 11) ∨
      (acc = 13 ∧ tmp = 14 ∧ limit = 11))
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel start w m)
    (value : SourceOp.Borrow domain m p (b::bs)) (cursor : w 10 = p)
    (stop : w limit = p + (b::bs).length) :
    ∃ n t, Preserved w t ∧ (acc = 13 → t 12 = w 12) ∧
      (t acc = 0 ↔ w acc = 0 ∧ (b::bs).all (· == 0) = true) ∧
      Link.AtPC text domain s n (start+4) t m := by
  induction bs generalizing w p fuel b
  all_goals
    have room := value.room
    rw [List.length_cons] at room stop
    let r := mergeByte rv w acc tmp b.toNat
    have facts : Preserved w r ∧ r 10 = p+1 ∧ r limit = w limit ∧
        r acc = b.toNat ||| w acc := by
      have inc : rv.plus (w 10) 1 = p+1 := by
        rw [cursor]; exact Nat.mod_eq_of_lt (by omega)
      rcases regs with (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;>
        exact ⟨((Preserved.put_reg _ _ _ rfl).trans (.put_reg _ _ _ rfl)).trans
          (.put_reg _ _ _ rfl),inc,rfl,rfl⟩
    obtain ⟨held,next,limitEq,accEq⟩ := facts
    have saved : acc = 13 → r 12 = w 12 := by
      intro isOr
      rcases regs with (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> first | rfl | contradiction
    have step : Link.AtPC text domain s (fuel+4)
        (if p+1 ≠ w limit then start else start+4) r m := by
      apply hit.then_segment image (by decide)
      rw [code.step,cursor,show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun k lo hi =>
        value.mapped k lo (by rw [List.length_cons]; omega)) (value.bytes 0 b rfl) ?_
      dsimp only
      rw [show mergeByte rv w acc tmp b.toNat 10 = p+1 from next]
      split <;> exact Link.Reaches.tail _ _ _ _
    have zero : r acc = 0 ↔ b = 0 ∧ w acc = 0 := by
      rw [accEq,Nat.or_eq_zero_iff,show b.toNat = 0 ↔ b = 0 from @UInt8.toNat_inj b 0]
  case nil =>
    rw [if_neg (by simp [stop])] at step
    exact ⟨_,_,held,saved,by simp [zero,and_comm],step⟩
  case cons c cs ih =>
    rw [if_pos (by simp [stop])] at step
    obtain ⟨n,t',same,kept,result,back⟩ := ih step value.tail next (by rw [limitEq,stop]; omega)
    exact ⟨n,t',held.trans same,fun h => (kept h).trans (saved h),
      by simp [result, zero, and_assoc, and_left_comm, and_comm],back⟩


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp
