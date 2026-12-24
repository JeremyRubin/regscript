import Link.Operands

/-! All integer operations, including writes to saved registers.
Check the bound before converting any natural number to a Sail word. -/
namespace RegScript.RV64.SailProof.Link

open LeanRV64D LeanRV64D.Defs LeanRV64D.Functions LeanRV64D.Functions.Flat

noncomputable section

variable {pc d a b : Nat} {tag : Op} {op : instruction}

private theorem sign_bound {n v : Nat} (small : n ≤ 64) (fits : v < 2^n) :
    sx n v < 2^64 := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) small
  unfold sx
  split <;> omega

private theorem lt_bound (x y : Nat) : rv.ltU x y < 2^64 := by
  change sltu x y < _
  unfold sltu
  split <;> decide

private theorem shifted (x y : Nat) : rv.shift x y < 2^64 :=
  sign_bound (by decide) (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (Nat.mod_lt _ (by decide)))

def Binary : Op → Bool
  | .add | .sub | .sll | .srl | .slt | .sltu | .and | .or | .xor
  | .addw | .subw | .sllw | .srlw | .mul | .mulhu | .divuw | .divu => true
  | _ => false

theorem binary_sound (kind : Binary tag = true)
    (h : toSail pc (.mk tag d a b) = some op) : Sound pc (.mk tag d a b) op := by
  cases tag <;> simp only [Binary, Bool.false_eq_true] at kind
  all_goals
    unpackOperands
    obtain ⟨_, ra, _, rb, _, rd, rfl⟩ := h
    obtain ⟨x, rfl, rfl⟩ := reg_eq ra
    obtain ⟨y, rfl, rfl⟩ := reg_eq rb
    obtain ⟨z, rfl, rfl⟩ := reg_eq rd
  case add =>
    exact binary_rule (add_eq (.Regidx x) (.Regidx y) (.Regidx z))
      (fun _ _ => Nat.mod_lt _ (by decide)) (fun _ _ _ => rfl)
  case sub =>
    exact binary_rule (sub_eq (.Regidx x) (.Regidx y) (.Regidx z))
      (fun _ _ => Nat.mod_lt _ (by decide)) (fun _ _ _ => rfl)
  case sll =>
    exact binary_rule (sll_eq (.Regidx x) (.Regidx y) (.Regidx z))
      (fun _ _ => Nat.mod_lt _ (by decide)) (fun _ _ _ => rfl)
  case srl =>
    exact binary_rule (srl_eq (.Regidx x) (.Regidx y) (.Regidx z))
      (fun v _ => Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) v.isLt) (fun _ _ _ => rfl)
  case slt =>
    exact binary_rule (slt_eq (.Regidx x) (.Regidx y) (.Regidx z))
      (fun _ _ => lt_bound _ _) (fun _ _ _ => rfl)
  case sltu =>
    exact binary_rule (sltu_eq (.Regidx x) (.Regidx y) (.Regidx z))
      (fun _ _ => lt_bound _ _) (fun _ _ _ => rfl)
  case and =>
    exact binary_rule (and_eq (.Regidx x) (.Regidx y) (.Regidx z))
      (fun _ w => Nat.and_lt_two_pow _ w.isLt) (fun _ _ _ => rfl)
  case or =>
    exact binary_rule (or_eq (.Regidx x) (.Regidx y) (.Regidx z))
      (fun v w => Nat.or_lt_two_pow v.isLt w.isLt) (fun _ _ _ => rfl)
  case xor =>
    exact binary_rule (xor_eq (.Regidx x) (.Regidx y) (.Regidx z))
      (fun v w => Nat.xor_lt_two_pow v.isLt w.isLt) (fun _ _ _ => rfl)
  case addw =>
    exact binary_rule (addw_eq (.Regidx x) (.Regidx y) (.Regidx z))
      (fun _ _ => sign_bound (by decide) (Nat.mod_lt _ (by decide))) (fun _ _ _ => rfl)
  case subw =>
    exact binary_rule (subw_eq (.Regidx x) (.Regidx y) (.Regidx z))
      (fun _ _ => sign_bound (by decide) (Nat.mod_lt _ (by decide))) (fun _ _ _ => rfl)
  case sllw =>
    exact binary_rule (sllw_eq (.Regidx x) (.Regidx y) (.Regidx z))
      (fun _ _ => sign_bound (by decide) (Nat.mod_lt _ (by decide))) (fun _ _ _ => rfl)
  case srlw =>
    exact binary_rule (srlw_eq (.Regidx x) (.Regidx y) (.Regidx z))
      (fun _ _ => shifted _ _) (fun _ _ _ => rfl)
  case mul =>
    exact binary_rule (mul_eq (.Regidx x) (.Regidx y) (.Regidx z))
      (fun _ _ => Nat.mod_lt _ (by decide)) (fun _ _ _ => rfl)
  case mulhu =>
    refine binary_rule (mulhu_eq (.Regidx x) (.Regidx y) (.Regidx z)) ?_ (fun _ _ _ => rfl)
    intro v w
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.mul_lt_mul_of_lt_of_lt v.isLt w.isLt)
  case divu =>
    refine binary_rule (divu_eq (.Regidx x) (.Regidx y) (.Regidx z)) ?_ (fun _ _ _ => rfl)
    intro v w
    change divu _ _ < _
    unfold divu
    split
    · decide
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) v.isLt
  case divuw =>
    refine binary_rule (divuw_eq (.Regidx x) (.Regidx y) (.Regidx z)) ?_ (fun _ _ _ => rfl)
    intro v w
    change divuw _ _ < _
    unfold divuw
    apply sign_bound (by decide)
    split
    · decide
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))

def Immediate : Op → Bool
  | .addi | .slti | .sltiu | .andi | .ori | .xori | .addiw => true
  | _ => false

theorem immediate_sound (kind : Immediate tag = true)
    (h : toSail pc (.mk tag d a b) = some op) : Sound pc (.mk tag d a b) op := by
  cases tag <;> simp only [Immediate, Bool.false_eq_true] at kind
  all_goals
    unpackOperands
    obtain ⟨_, ra, imm, rb, _, rd, rfl⟩ := h
    obtain ⟨x, rfl, rfl⟩ := reg_eq ra
    obtain ⟨z, rfl, rfl⟩ := reg_eq rd
    rw [imm_eq rb]
  case addi =>
    exact unary_rule (addi_eq (.Regidx x) (.Regidx z) imm)
      (fun _ => Nat.mod_lt _ (by decide)) (fun _ _ _ => rfl)
  case slti =>
    exact unary_rule (slti_eq (.Regidx x) (.Regidx z) imm)
      (fun _ => lt_bound _ _) (fun _ _ _ => rfl)
  case sltiu =>
    exact unary_rule (sltiu_eq (.Regidx x) (.Regidx z) imm)
      (fun _ => lt_bound _ _) (fun _ _ _ => rfl)
  case andi =>
    exact unary_rule (andi_eq (.Regidx x) (.Regidx z) imm)
      (fun v => Nat.lt_of_le_of_lt Nat.and_le_left v.isLt) (fun _ _ _ => rfl)
  case ori =>
    exact unary_rule (ori_eq (.Regidx x) (.Regidx z) imm)
      (fun v => Nat.or_lt_two_pow v.isLt (sign_bound (by decide) imm.isLt)) (fun _ _ _ => rfl)
  case xori =>
    exact unary_rule (xori_eq (.Regidx x) (.Regidx z) imm)
      (fun v => Nat.xor_lt_two_pow v.isLt (sign_bound (by decide) imm.isLt)) (fun _ _ _ => rfl)
  case addiw =>
    exact unary_rule (addiw_eq (.Regidx x) (.Regidx z) imm)
      (fun _ => sign_bound (by decide) (Nat.mod_lt _ (by decide))) (fun _ _ _ => rfl)

def Shift : Op → Bool
  | .slli | .srli | .srai | .slliw | .srliw => true
  | _ => false

theorem shift_sound (kind : Shift tag = true)
    (h : toSail pc (.mk tag d a b) = some op) : Sound pc (.mk tag d a b) op := by
  cases tag <;> simp only [Shift, Bool.false_eq_true] at kind
  all_goals
    unpackOperands
    obtain ⟨_, ra, imm, rb, _, rd, rfl⟩ := h
    obtain ⟨x, rfl, rfl⟩ := reg_eq ra
    obtain ⟨z, rfl, rfl⟩ := reg_eq rd
    rw [field_eq rb]
  case slli =>
    exact unary_rule (slli_eq (.Regidx x) (.Regidx z) imm)
      (fun _ => Nat.mod_lt _ (by decide)) (fun _ _ _ => rfl)
  case srli =>
    exact unary_rule (srli_eq (.Regidx x) (.Regidx z) imm)
      (fun v => Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) v.isLt) (fun _ _ _ => rfl)
  case srai =>
    exact unary_rule (srai_eq (.Regidx x) (.Regidx z) imm)
      (fun v => ((BitVec.ofNat 64 v.toNat).sshiftRight imm.toNat).isLt) (fun _ _ _ => rfl)
  case slliw =>
    exact unary_rule (slliw_eq (.Regidx x) (.Regidx z) imm)
      (fun _ => sign_bound (by decide) (Nat.mod_lt _ (by decide))) (fun _ _ _ => rfl)
  case srliw =>
    exact unary_rule (srliw_eq (.Regidx x) (.Regidx z) imm)
      (fun _ => shifted _ _) (fun _ _ _ => rfl)

theorem lui_sound (h : toSail pc (.mk .lui d a b) = some op) :
    Sound pc (.mk .lui d a b) op := by
  unpackOperands
  obtain ⟨_, _, u, ub, _, rd, rfl⟩ := h
  obtain ⟨z, rfl, rfl⟩ := reg_eq rd
  rw [upper_eq ub]
  refine assignment (d := z) (f := fun _ _ => sx 32 (u.toNat * 4096)) ?_ (fun _ _ _ => rfl)
  intro s r _ _
  have fits := sign_bound (n := 32) (v := u.toNat * 4096) (by decide) (by have := u.isLt; omega)
  refine ⟨BitVec.ofNat 64 _, Nat.mod_eq_of_lt fits, ?_⟩
  change execute_UTYPE u (.Regidx z) .LUI s = _
  rw [lui_eq]
  simp only [Bind.bind, EStateM.bind, write_eq]
  rfl

theorem auipc_sound (h : toSail pc (.mk .auipc d a b) = some op) :
    Sound pc (.mk .auipc d a b) op := by
  unpackOperands
  obtain ⟨_, _, u, ub, _, rd, rfl⟩ := h
  obtain ⟨z, rfl, rfl⟩ := reg_eq rd
  rw [upper_eq ub]
  refine assignment (d := z) (f := fun q _ => auipc (address q) (sx 32 (u.toNat * 4096)))
    ?_ (fun _ _ _ => rfl)
  intro s r fits regs
  have addr : (ptr pc).toNat = address pc :=
    Nat.mod_eq_of_lt (by unfold address at *; omega)
  have bound : auipc (address pc) (sx 32 (u.toNat * 4096)) < 2^64 := Nat.mod_lt _ (by decide)
  refine ⟨BitVec.ofNat 64 _, Nat.mod_eq_of_lt bound, ?_⟩
  change execute_UTYPE u (.Regidx z) .AUIPC s = _
  rw [auipc_eq]
  simp only [get_arch_pc, Bind.bind, EStateM.bind, read_of_get regs.here, addr, write_eq]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
