import Link.Operands

/-! Discharge the continuation after each load or store. The backing
requirement follows the value read from the current RAM. -/
namespace RegScript.RV64.SailProof.Link

open LeanRV64D LeanRV64D.Defs LeanRV64D.Functions LeanRV64D.Functions.Flat

noncomputable section

variable {pc d a b : Nat} {tag : Op} {op : instruction} {i : Insn}
  {base dst : Index} {off : BitVec 12} {n : Nat} {unsigned : Bool}

private theorem load_rule (width : n ≤ 8)
    (model : ∀ words r k, linkedStep rv words i pc r k =
      .read n (effective r base off) fun v => k (pc+1) (put r dst.toNat (extend n unsigned v))) :
    Sound pc i (.LOAD (off, .Regidx base, .Regidx dst, unsigned, n)) where
  step {words s r m domain k exit} _ h ram path := by
    rw [model] at path
    obtain ⟨t, run, mem, post⟩ := load_effect dst unsigned width h ram
      (show Mapped domain n (effective r base off) from path.backed.1)
    exact ⟨t, run, Or.inr ⟨_, _, _, post, mem, path.backed.2, path.result⟩⟩

def Load : Op → Bool
  | .lb | .lh | .lw | .ld | .lbu | .lhu | .lwu => true
  | _ => false

theorem load_sound (kind : Load tag = true)
    (h : toSail pc (.mk tag d a b) = some op) : Sound pc (.mk tag d a b) op := by
  cases tag <;> simp only [Load, Bool.false_eq_true] at kind
  all_goals
    unpackOperands
    obtain ⟨_, ra, imm, rb, _, rd, rfl⟩ := h
    obtain ⟨x, rfl, rfl⟩ := reg_eq ra
    obtain ⟨z, rfl, rfl⟩ := reg_eq rd
    rw [imm_eq rb]
    apply load_rule (by decide)
    intro words r k
    try rfl
  have eq (v : Nat) : extend 8 false v = v := by
    change sx 64 v = v
    simp [sx]
  simp only [eq]
  rfl

private theorem store_rule (pos : 0 < n) (width : n ≤ 8)
    (model : ∀ words r k, get r dst.toNat < 2^64 → linkedStep rv words i pc r k =
      .write n (effective r base off) (get r dst.toNat % 2^(8*n)) (k (pc+1) r)) :
    Sound pc i (.STORE (off, .Regidx dst, .Regidx base, n)) where
  step {words s r m domain k exit} _ h ram path := by
    obtain ⟨v, val, _⟩ := h.gprs.read dst
    rw [model _ _ _ (val ▸ v.isLt)] at path
    obtain ⟨t, run, mem, post⟩ := store_effect dst pos width h ram base off
    exact ⟨t, run, Or.inr ⟨_, _, _, post, mem, path.backed, path.result⟩⟩

def Store : Op → Bool
  | .sb | .sh | .sw | .sd => true
  | _ => false

theorem store_sound (kind : Store tag = true)
    (h : toSail pc (.mk tag d a b) = some op) : Sound pc (.mk tag d a b) op := by
  cases tag <;> simp only [Store, Bool.false_eq_true] at kind
  all_goals
    unpackOperands
    obtain ⟨_, ra, imm, rb, _, rd, rfl⟩ := h
    obtain ⟨x, rfl, rfl⟩ := reg_eq ra
    obtain ⟨z, rfl, rfl⟩ := reg_eq rd
    rw [imm_eq rb]
    apply store_rule (by decide) (by decide)
    intro words r k bound
    try rfl
  rw [show 8*8 = 64 by decide, Nat.mod_eq_of_lt bound]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
