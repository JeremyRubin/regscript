import Link.Step

/-! Recover exact operands from the translation used by the image proofs.
In particular the destination or the immediate may not be truncated. -/
namespace RegScript.RV64.SailProof.Link

open LeanRV64D LeanRV64D.Defs LeanRV64D.Functions LeanRV64D.Functions.Flat

noncomputable section

theorem field_eq {n x : Nat} {b : BitVec n} (h : Operand.field n x = some b) :
    x = b.toNat := by
  unfold Operand.field at h
  split at h
  · obtain rfl := Option.some.inj h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by assumption)]
  · contradiction

theorem reg_eq {x : Nat} {r : regidx} (h : Operand.reg x = some r) :
    ∃ a : Index, x = a.toNat ∧ r = .Regidx a := by
  simp only [Operand.reg, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨a, raw, rfl⟩ := h
  exact ⟨a, field_eq raw, rfl⟩

private theorem guarded {α : Type} {ok : Bool} {x y : α}
    (h : (do guard (ok = true); pure x) = some y) : ok = true ∧ x = y := by
  cases ok
  · cases h
  · exact ⟨rfl, Option.some.inj h⟩

theorem imm_eq {n x : Nat} {b : BitVec n} (h : Operand.imm n x = some b) :
    x = sx n b.toNat := by
  unfold Operand.imm at h
  obtain ⟨val, rfl⟩ := guarded h
  exact (eq_of_beq val).symm

theorem upper_eq {x : Nat} {b : BitVec 20} (h : Operand.upper x = some b) :
    x = sx 32 (b.toNat * 4096) := by
  unfold Operand.upper at h
  obtain ⟨val, rfl⟩ := guarded h
  exact (eq_of_beq val).symm

theorem lands {n pc dest : Nat} {b : BitVec n} (h : Operand.offset n pc dest = some b) :
    BitVec.ofNat 64 (add (ptr pc).toNat (sx n b.toNat)) = ptr dest := by
  have val : add (4*pc) (sx n b.toNat) = 4*dest := by
    unfold Operand.offset at h
    obtain ⟨val, rfl⟩ := guarded h
    exact eq_of_beq val
  unfold ptr address add at *
  rw [BitVec.toNat_ofNat, Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mod_mod, val]
  exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, Nat.mod_mod])

macro "unpackOperands" : tactic =>
  `(tactic| simp only [toSail, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at *)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
