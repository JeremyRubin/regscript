import RegScript.CSourceCharge

namespace RegScript.CSource.Charge

/-- A funded interpreter begins with two uint32 counters whose sum fits.
The invariant follows every physical debit and makes the published spent
field recoverable from the initial and final balance. -/
structure Balance where
  work : Work
  fits : work.spent.toNat + work.remaining.toNat < 2^32

private theorem paid {w next : Work} {n : Nat} (fits : w.spent.toNat+w.remaining.toNat < 2^32)
    (ok : debit n w = some (true,next)) :
    next.spent.toNat = w.spent.toNat+n ∧ next.remaining.toNat = w.remaining.toNat-n ∧
      next.spent.toNat+next.remaining.toNat = w.spent.toNat+w.remaining.toNat := by
  by_cases enough : n ≤ w.remaining.toNat
  · obtain ⟨r,h,spent,remaining⟩ := debit_accounting w n fits enough
    rw [h] at ok
    cases ok
    exact ⟨spent,remaining,by omega⟩
  · rw [debit_eq,if_pos (by omega)] at ok
    cases ok

def Balance.pay (b : Balance) (n : Nat) : Option Balance :=
  match h : debit n b.work with
  | some (true,w) => some ⟨w,by rw [(paid b.fits h).2.2]; exact b.fits⟩
  | _ => none

theorem Balance.observed (b : Balance) (n : Nat) :
    (b.pay n).map (·.work.remaining.toNat) =
      (if n ≤ b.work.remaining.toNat then some (b.work.remaining.toNat-n) else none) := by
  unfold Balance.pay
  by_cases enough : n ≤ b.work.remaining.toNat
  · obtain ⟨r,h,_,rem⟩ := debit_accounting b.work n b.fits enough
    rw [if_pos enough]
    split
    · rename_i w found
      rw [h] at found
      cases found
      exact congrArg some rem
    · simp_all
  · have h : debit n b.work = some (false,b.work) := by rw [debit_eq,if_pos (by omega)]
    simp [h,enough]

theorem Balance.conserves (b next : Balance) (n : Nat) (ok : b.pay n = some next) :
    next.work.spent.toNat+next.work.remaining.toNat = b.work.spent.toNat+b.work.remaining.toNat ∧
    next.work.remaining.toNat ≤ b.work.remaining.toNat := by
  unfold Balance.pay at ok
  split at ok
  · rename_i w h
    cases ok
    have result := paid b.fits h
    exact ⟨result.2.2,by dsimp only; rw [result.2.1]; omega⟩
  · contradiction

/-- Additivity and monotonicity hold for any finite stream of charges,
including charges inserted by the directory, control walker or bank. -/
theorem charges_conserve (charges : List Nat) (initial final : Balance)
    (done : charges.foldlM Balance.pay initial = some final) :
    final.work.spent.toNat+final.work.remaining.toNat = initial.work.spent.toNat+initial.work.remaining.toNat ∧
    final.work.remaining.toNat ≤ initial.work.remaining.toNat := by
  induction charges generalizing initial with
  | nil => simp at done; subst final; exact ⟨rfl,Nat.le_refl _⟩
  | cons n rest ih =>
    cases out : initial.pay n with
    | none => simp [List.foldlM_cons,out] at done
    | some after =>
      simp [List.foldlM_cons,out] at done
      have prev := initial.conserves after n out
      have step := ih after done
      exact ⟨step.1.trans prev.1,Nat.le_trans step.2 prev.2⟩

theorem charges_spent (charges : List Nat) (initial final : Balance)
    (done : charges.foldlM Balance.pay initial = some final) :
    final.work.spent.toNat = initial.work.spent.toNat +
      (initial.work.remaining.toNat-final.work.remaining.toNat) := by
  have h := charges_conserve charges initial final done
  omega

end RegScript.CSource.Charge
