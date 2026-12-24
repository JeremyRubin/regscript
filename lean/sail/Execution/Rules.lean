import Execution.Run

/-! Local simulation rules. Use Sail's actual register effects in every
case. A value must fit *before* it is written to a 64-bit register. -/
namespace RegScript.RV64.SailProof

open LeanRV64D LeanRV64D.Defs LeanRV64D.Functions

noncomputable section

variable {pc : Nat} {op : instruction} {i : Insn} {a b d : Index}

private theorem assignment {s : Cpu} {r : Registers} {v : Nat}
    (h : Staged s r (ptr pc) (ptr (pc+1))) (vol : volatile d.toNat = true)
    (ne : i ≠ retInsn) (fits : v < 2^64)
    (model : ∀ k, step rv i pc r k = k (pc+1) (put r d.toNat v)) :
    Successor pc i r (write s d (BitVec.ofNat 64 v)) := by
  rw [Successor, if_neg ne]
  have post := h.write d (BitVec.ofNat 64 v)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at post
  refine ⟨_, _, post, ?_, model⟩
  intro j saved
  have diff : j ≠ d.toNat := by intro e; rw [e, vol] at saved; contradiction
  exact if_neg diff

private theorem binary_rule {f : Nat → Nat → Nat}
    (exec : execute_subset op = binary (.Regidx a) (.Regidx b) (.Regidx d) f)
    (vol : volatile d.toNat = true) (ne : i ≠ retInsn)
    (fits : ∀ x y : Word, f x.toNat y.toNat < 2^64)
    (model : ∀ r k, step rv i pc r k =
      k (pc+1) (put r d.toNat (f (get r a.toNat) (get r b.toNat)))) :
    Correct pc op i where
  effect {s r} h _ := by
    obtain ⟨x, hx, rx⟩ := h.gprs.read a
    obtain ⟨y, hy, ry⟩ := h.gprs.read b
    refine ⟨_, ?_, write_mem _ _ _, assignment h vol ne (fits x y) ?_⟩
    · simp only [exec, binary, Bind.bind, EStateM.bind, rx, ry, write_eq]
      rfl
    · rw [hx, hy]
      exact model r

private theorem unary_rule {f : Nat → Nat}
    (exec : execute_subset op = unary (.Regidx a) (.Regidx d) f)
    (vol : volatile d.toNat = true) (ne : i ≠ retInsn)
    (fits : ∀ x : Word, f x.toNat < 2^64)
    (model : ∀ r k, step rv i pc r k = k (pc+1) (put r d.toNat (f (get r a.toNat)))) :
    Correct pc op i where
  effect {s r} h _ := by
    obtain ⟨x, hx, rx⟩ := h.gprs.read a
    refine ⟨_, ?_, write_mem _ _ _, assignment h vol ne (fits x) ?_⟩
    · simp only [exec, unary, Bind.bind, EStateM.bind, rx, write_eq]
      rfl
    · rw [hx]
      exact model r

private theorem aligned_target {x : Nat} (bound : x < 2^64) (aligned : x % 4 = 0) :
    jalrTarget x (sx 12 0) = x := by
  have e : (x / 2) <<< 1 = x := by rw [Nat.shiftLeft_eq]; omega
  change (x + 0) % 2^64 &&& ((2^63-1) <<< 1) = x
  rw [Nat.add_zero, Nat.mod_eq_of_lt bound]
  calc
    _ = ((x / 2) <<< 1) &&& ((2^63-1) <<< 1) := by rw [e]
    _ = x := by rw [← Nat.shiftLeft_and_distrib, Nat.and_two_pow_sub_one_eq_mod,
                    Nat.mod_eq_of_lt (by omega), e]

theorem ret_rule :
    Correct pc (.JALR (0#12, .Regidx 1, .Regidx 0)) retInsn where
  effect {s r} h aligned := by
    obtain ⟨base, eq, read⟩ := h.gprs.read 1
    change base.toNat = r 1 at eq
    have bound : r 1 < 2^64 := eq ▸ base.isLt
    let target := BitVec.ofNat 64 (r 1)
    have jump := h.toProfile.jump target (by
      rw [show target.toNat = r 1 from Nat.mod_eq_of_lt bound, aligned])
    unfold target at jump
    have link : get_next_pc () s = .ok (ptr (pc+1)) s := read_of_get h.target
    refine ⟨setReg s .nextPC target, ?_, rfl, ?_⟩
    · change execute_JALR 0#12 (.Regidx 1) (.Regidx 0) s = _
      rw [jalr_eq]
      simp only [Bind.bind, EStateM.bind, h.toProfile.elp, link, read, jumpAndLink, eq,
        show (0#12).toNat = 0 from rfl, aligned_target bound aligned, jump, RETIRE_SUCCESS]
      rfl
    · rw [Successor, if_pos rfl]
      exact h.toReady.stage target

theorem add_rule (vol : volatile d.toNat = true) :
    Correct pc (.RTYPE (.Regidx b, .Regidx a, .Regidx d, .ADD))
      (.mk .add d.toNat a.toNat b.toNat) :=
  binary_rule (add_eq (.Regidx a) (.Regidx b) (.Regidx d)) vol (by intro h; cases h)
    (fun _ _ => Nat.mod_lt _ (by decide)) (fun _ _ => rfl)

theorem addi_rule {imm : BitVec 12} (vol : volatile d.toNat = true) :
    Correct pc (.ITYPE (imm, .Regidx a, .Regidx d, .ADDI))
      (.mk .addi d.toNat a.toNat (sx 12 imm.toNat)) :=
  unary_rule (addi_eq (.Regidx a) (.Regidx d) imm) vol (by intro h; cases h)
    (fun _ => Nat.mod_lt _ (by decide)) (fun _ _ => rfl)

theorem divu_rule (vol : volatile d.toNat = true) :
    Correct pc (.DIV (.Regidx b, .Regidx a, .Regidx d, true))
      (.mk .divu d.toNat a.toNat b.toNat) :=
  binary_rule (divu_eq (.Regidx a) (.Regidx b) (.Regidx d)) vol (by intro h; cases h)
    (by intro x y; change divu _ _ < _; unfold divu; split
        · decide
        · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt) (fun _ _ => rfl)

theorem sub_rule (vol : volatile d.toNat = true) :
    Correct pc (.RTYPE (.Regidx b, .Regidx a, .Regidx d, .SUB))
      (.mk .sub d.toNat a.toNat b.toNat) :=
  binary_rule (sub_eq (.Regidx a) (.Regidx b) (.Regidx d)) vol (by intro h; cases h)
    (fun _ _ => Nat.mod_lt _ (by decide)) (fun _ _ => rfl)

theorem mul_rule (vol : volatile d.toNat = true) :
    Correct pc (.MUL (.Regidx b, .Regidx a, .Regidx d, ⟨.Low, .Signed, .Signed⟩))
      (.mk .mul d.toNat a.toNat b.toNat) :=
  binary_rule (mul_eq (.Regidx a) (.Regidx b) (.Regidx d)) vol (by intro h; cases h)
    (fun _ _ => Nat.mod_lt _ (by decide)) (fun _ _ => rfl)

theorem and_rule (vol : volatile d.toNat = true) :
    Correct pc (.RTYPE (.Regidx b, .Regidx a, .Regidx d, .AND))
      (.mk .and d.toNat a.toNat b.toNat) :=
  binary_rule (and_eq (.Regidx a) (.Regidx b) (.Regidx d)) vol (by intro h; cases h)
    (fun _ y => Nat.and_lt_two_pow _ y.isLt) (fun _ _ => rfl)

theorem or_rule (vol : volatile d.toNat = true) :
    Correct pc (.RTYPE (.Regidx b, .Regidx a, .Regidx d, .OR))
      (.mk .or d.toNat a.toNat b.toNat) :=
  binary_rule (or_eq (.Regidx a) (.Regidx b) (.Regidx d)) vol (by intro h; cases h)
    (fun x y => Nat.or_lt_two_pow x.isLt y.isLt) (fun _ _ => rfl)

theorem sltu_rule (vol : volatile d.toNat = true) :
    Correct pc (.RTYPE (.Regidx b, .Regidx a, .Regidx d, .SLTU))
      (.mk .sltu d.toNat a.toNat b.toNat) :=
  binary_rule (sltu_eq (.Regidx a) (.Regidx b) (.Regidx d)) vol (by intro h; cases h)
    (by intro x y; change sltu _ _ < _; unfold sltu; split <;> decide) (fun _ _ => rfl)

theorem slli_rule {imm : BitVec 6} (vol : volatile d.toNat = true) :
    Correct pc (.SHIFTIOP (imm, .Regidx a, .Regidx d, .SLLI))
      (.mk .slli d.toNat a.toNat imm.toNat) :=
  unary_rule (slli_eq (.Regidx a) (.Regidx d) imm) vol (by intro h; cases h)
    (fun _ => Nat.mod_lt _ (by decide)) (fun _ _ => rfl)

theorem srli_rule {imm : BitVec 6} (vol : volatile d.toNat = true) :
    Correct pc (.SHIFTIOP (imm, .Regidx a, .Regidx d, .SRLI))
      (.mk .srli d.toNat a.toNat imm.toNat) :=
  unary_rule (srli_eq (.Regidx a) (.Regidx d) imm) vol (by intro h; cases h)
    (fun x => Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) x.isLt) (fun _ _ => rfl)

theorem andi_rule {imm : BitVec 12} (vol : volatile d.toNat = true) :
    Correct pc (.ITYPE (imm, .Regidx a, .Regidx d, .ANDI))
      (.mk .andi d.toNat a.toNat (sx 12 imm.toNat)) :=
  unary_rule (andi_eq (.Regidx a) (.Regidx d) imm) vol (by intro h; cases h)
    (fun x => Nat.lt_of_le_of_lt Nat.and_le_left x.isLt) (fun _ _ => rfl)

private theorem sx_bound {n x : Nat} (bits : n ≤ 64) (bound : x < 2^n) :
    sx n x < 2^64 := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) bits
  unfold sx
  split <;> omega

theorem xori_rule {imm : BitVec 12} (vol : volatile d.toNat = true) :
    Correct pc (.ITYPE (imm, .Regidx a, .Regidx d, .XORI))
      (.mk .xori d.toNat a.toNat (sx 12 imm.toNat)) :=
  unary_rule (xori_eq (.Regidx a) (.Regidx d) imm) vol (by intro h; cases h)
    (fun x => Nat.xor_lt_two_pow x.isLt (sx_bound (by decide) imm.isLt)) (fun _ _ => rfl)

theorem addiw_rule {imm : BitVec 12} (vol : volatile d.toNat = true) :
    Correct pc (.ADDIW (imm, .Regidx a, .Regidx d))
      (.mk .addiw d.toNat a.toNat (sx 12 imm.toNat)) :=
  unary_rule (addiw_eq (.Regidx a) (.Regidx d) imm) vol (by intro h; cases h)
    (fun _ => sx_bound (by decide) (Nat.mod_lt _ (by decide))) (fun _ _ => rfl)

theorem srliw_rule {imm : BitVec 5} (vol : volatile d.toNat = true) :
    Correct pc (.SHIFTIWOP (imm, .Regidx a, .Regidx d, .SRLIW))
      (.mk .srliw d.toNat a.toNat imm.toNat) :=
  unary_rule (srliw_eq (.Regidx a) (.Regidx d) imm) vol (by intro h; cases h)
    (fun _ => sx_bound (by decide)
      (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (Nat.mod_lt _ (by decide)))) (fun _ _ => rfl)

theorem lui_rule {u : BitVec 20} (vol : volatile d.toNat = true) :
    Correct pc (.UTYPE (u, .Regidx d, .LUI)) (.mk .lui d.toNat 0 (sx 32 (u.toNat * 4096))) where
  effect {s r} h _ := by
    have fits := sx_bound (n := 32) (x := u.toNat * 4096) (by decide) (by have := u.isLt; omega)
    refine ⟨_, ?_, write_mem _ _ _, assignment h vol (by intro e; cases e) fits (fun _ => rfl)⟩
    change execute_UTYPE u (.Regidx d) .LUI s = _
    rw [lui_eq]
    simp only [Bind.bind, EStateM.bind, write_eq]
    rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
