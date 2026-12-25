import ExecPolicyScriptDecodeStep

/-! Accumulate the little-endian digits. The only allowed skipped
  digit is a ninth byte whose magnitude bits are all zero. -/
namespace RegScript.RV64.SailProof.PolicyOp.ScriptDecode

noncomputable section

set_option maxRecDepth 1536
set_option maxHeartbeats 1200000

open VM.CPolicyWord

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m : RAM} {text : List Nat}
  {site pc fuel p dst i j acc : Nat} {neg : Bool} {x : UInt64} {b top : UInt8} {xs : Bytes}

variable {count : Nat}

private theorem Code.finishNat (code : Code (loadLinked text 0) site) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site+37) w m) (caller : Caller v pc)
    (kept : Preserved v w) (ptr : w 12 = dst) (room : dst+8 < 2^64)
    (value : w 13 = acc) (sign : w 14 = neg.toNat) :
    Result text domain s v m pc dst (answer neg acc.toUInt64) := by
  have bound : acc < 2^64 := by
    obtain ⟨_, _, ready, _⟩ := hit
    obtain ⟨word, eq, _⟩ := ready.gprs 12
    change word.toNat = w 13 at eq
    rw [← value, ← eq]
    exact word.isLt
  exact code.finish image hit caller kept ptr room
    (value.trans (Nat.mod_eq_of_lt bound).symm) sign

theorem Code.loop (code : Code (loadLinked text 0) site) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site+33) w m) (caller : Caller v pc)
    (room : dst+8 < 2^64) (span : SourceOp.Borrow domain m p (xs ++ [top]))
    (state : Loop v w dst p count xs.length i acc neg)
    (digits : count = xs.length+1 ∨ (count = xs.length ∧ top%128 = 0))
    (positive : 1 ≤ count) (size : i+count ≤ 8) :
    Result text domain s v m pc dst (answer neg (acc + 256 ^ i * magnitude xs top).toUInt64) := by
  induction xs generalizing p i acc w count fuel with
  | nil =>
    simp only [List.length_nil] at digits
    have one : count = 1 := by omega
    obtain ⟨n,u,next,held,out,value,sign,_⟩ :=
      code.step (xs := []) (b := top) image hit state span (by omega) ⟨positive, by simp [one]⟩
    rw [if_pos one] at next
    rw [magnitude]
    exact code.finishNat image next caller held out room value sign
  | cons b bs ih =>
    rw [List.cons_append] at span
    rw [List.length_cons] at state digits
    have len : (bs ++ [top]).length = bs.length+1 := by simp
    rw [← len] at state
    obtain ⟨n,u,next,held,out,value,sign,step⟩ :=
      code.step image hit state span (by omega) ⟨positive, by omega⟩
    rw [len, low, if_neg (by omega)] at value step
    rw [magnitude, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.add_assoc]
    by_cases one : count = 1
    · rw [if_pos one] at next
      have last : bs = [] := List.length_eq_zero_iff.mp (by omega)
      have empty : top%128 = 0 := (digits.resolve_left (by omega)).2
      rw [last, magnitude, empty, UInt8.toNat_zero, Nat.mul_zero, Nat.add_zero]
      exact code.finishNat image next caller held out room value sign
    rw [if_neg one] at next
    have rest := step one
    rw [Nat.add_sub_cancel] at rest
    refine ih next span.tail rest ?_ (by omega) (by omega)
    rcases digits with h | ⟨h,zero⟩
    · exact Or.inl (by omega)
    exact Or.inr ⟨by omega, zero⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ScriptDecode
