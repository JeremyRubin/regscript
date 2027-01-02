import WalkConstant
import WalkPolicyCall

/-! The literal path calls the generic policy scanner with kind zero.
The policy frame includes that kind byte. Both views leave the same
unread suffix, which is what the walker observes. -/
namespace RegScript.RV64.SailProof.WalkBatch.Constant

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w : Registers} {pc p len start compact take fuel : Nat}
  {m a : RAM} {s : Cpu} {text bytes : List Nat} {bs : List UInt8} {tag : UInt8}
  {addr policy byte policyCompact policyTake : Nat}

private theorem literalStep (plain : tag ≠ 255)
    (step : OperandStep text domain s v pc p len m
      (Wire.CPolicyFrame.framed 4 0 (tag::bs))) :
    OperandStep text domain s v pc p len m (ReleaseConstantFields.frame (tag::bs)) := by
  simp only [Wire.CPolicyFrame.framed, ReleaseConstantFields.frame, plain, ↓reduceIte,
    bind, Option.bind] at step ⊢
  cases read : VM.readCompact (tag::bs) with
  | none => rw [read] at step; exact step
  | some pair =>
    obtain ⟨k,rest⟩ := pair
    rw [read] at step
    dsimp only at step ⊢
    rw [fixed_span] at step ⊢
    rw [show 1 + Wire.compactWidth k + k = Wire.compactWidth k + k + 1 by omega,
      List.length_cons, List.drop_succ_cons] at step
    split at step
    · rw [if_pos (by omega)]; exact step
    rw [if_neg (by omega)]; exact step

theorem Reader.literal (r : Reader text start compact take)
    (policySites : PolicySites text bytes addr start policy byte policyCompact policyTake)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+94) w a)
    (live : Frame domain v pc w a) (same : Outside v a m)
    (input : OperandReader (v 12) p len a (tag::bs)) (rd : w 12 = v 12)
    (mode : w 8 ≠ 0) (plain : tag ≠ 255) (rom : Constants domain v addr bytes m) :
    OperandStep text domain s v pc p len m (ReleaseConstantFields.frame (tag::bs)) := by
  have test := r.code.mode w
  rw [if_neg mode] at test
  have call := hit.then_tail r.leaf.toImage (by decide) test
  exact literalStep plain (policySites.literal.run (kind := 0) policySites.scanner
    policySites.literalReturn call live h input same rom rd rfl)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Constant
