import Link.Operands

/-! Branches, direct and indirect calls, tail calls and returns. Relative
targets must agree after relocation. JALR reads its old base register
before writing the link, even when both refer to the same register. -/
namespace RegScript.RV64.SailProof.Link

open LeanRV64D LeanRV64D.Defs LeanRV64D.Functions LeanRV64D.Functions.Flat

noncomputable section

variable {pc dest d a b : Nat} {tag : Op} {op : instruction} {i : Insn}
  {x y z : Index} {s : Cpu} {r : Registers}

private theorem aligned (q : Nat) : (ptr q).toNat % 4 = 0 := by
  rw [ptr, BitVec.toNat_ofNat]
  unfold address origin
  omega

private theorem branch_rule {off : BitVec 13} {take : Nat → Nat → Bool}
    (exec : execute_flat op = branch (.Regidx x) (.Regidx y) off take)
    (addr : BitVec.ofNat 64 (add (ptr pc).toNat (sx 13 off.toNat)) = ptr dest)
    (model : ∀ words r k, linkedStep rv words i pc r k =
      if take (get r x.toNat) (get r y.toNat) then k dest r else k (pc+1) r) :
    Sound pc i op where
  step {words s r m domain k exit} _ h ram path := by
    obtain ⟨u, hu, ru⟩ := h.gprs.read x
    obtain ⟨v, hv, rv'⟩ := h.gprs.read y
    change BitVec.ofNat 64 (rv.plus (ptr pc).toNat (rv.signed 13 off.toNat)) = _ at addr
    rw [model] at path
    cases test : take (get r x.toNat) (get r y.toNat) with
    | false =>
      rw [test, if_neg (by decide)] at path
      refine ⟨s, ?_, Or.inr ⟨_, _, _, h, ram, path⟩⟩
      simp only [exec, branch, Bind.bind, EStateM.bind, ru, rv', hu, hv,
        Pure.pure, EStateM.pure, test]
      rfl
    | true =>
      rw [test, if_pos rfl] at path
      refine ⟨_, ?_, Or.inr ⟨_, _, _, h.toReady.stage (ptr dest), ram.same rfl, path⟩⟩
      simp only [exec, branch, Bind.bind, EStateM.bind, ru, rv', hu, hv,
        Pure.pure, EStateM.pure, test, if_true, read_of_get h.here, addr]
      exact h.toProfile.jump (ptr dest) (aligned dest)

def Branch : Op → Bool
  | .beq | .bne | .blt | .bge | .bltu | .bgeu => true
  | _ => false

theorem branch_sound (kind : Branch tag = true)
    (h : toSail pc (.mk tag d a b) = some op) : Sound pc (.mk tag d a b) op := by
  cases tag <;> simp only [Branch, Bool.false_eq_true] at kind
  all_goals
    unpackOperands
    obtain ⟨_, ra, off, jump, _, rb, rfl⟩ := h
    obtain ⟨x, rfl, rfl⟩ := reg_eq ra
    obtain ⟨y, rfl, rfl⟩ := reg_eq rb
  case beq =>
    exact branch_rule (beq_eq (.Regidx x) (.Regidx y) off) (lands jump)
      (by intros; simp [linkedStep, step])
  case bne =>
    exact branch_rule (bne_eq (.Regidx x) (.Regidx y) off) (lands jump)
      (by intros; simp [linkedStep, step])
  case blt =>
    exact branch_rule (blt_eq (.Regidx x) (.Regidx y) off) (lands jump)
      (by intros; simp [linkedStep, step])
  case bge =>
    exact branch_rule (bge_eq (.Regidx x) (.Regidx y) off) (lands jump)
      (by intros; simp [linkedStep, step])
  case bltu =>
    exact branch_rule (bltu_eq (.Regidx x) (.Regidx y) off) (lands jump)
      (by intros; simp [linkedStep, step])
  case bgeu =>
    exact branch_rule (bgeu_eq (.Regidx x) (.Regidx y) off) (lands jump)
      (by intros; simp [linkedStep, step])

private def link (r : Registers) (pc : Nat) (z : Index) :=
  if z.toNat = 0 then r else put r z.toNat (address (pc+1))

private theorem jump_link {target : Word} (fits : address (pc+1) < 2^64)
    (h : Staged s r (ptr pc) (ptr (pc+1))) (z : Index) (ok : target.toNat % 4 = 0) :
    ∃ t, jumpAndLink (.Regidx z) (ptr (pc+1)) target s = .ok RETIRE_SUCCESS t ∧
      t.mem = s.mem ∧ Staged t (link r pc z) (ptr pc) target := by
  have ready := h.toReady.stage target
  refine ⟨write (setReg s .nextPC target) z (ptr (pc+1)), ?_,
    write_mem (setReg s .nextPC target) _ _, ?_⟩
  · simp only [jumpAndLink, Bind.bind, EStateM.bind, h.toProfile.jump target ok,
      RETIRE_SUCCESS, write_eq]
    rfl
  unfold link
  split
  · rename_i zero
    have eq : z = 0 := BitVec.eq_of_toNat_eq zero
    subst z
    exact ready
  · have post := ready.write z (ptr (pc+1))
    rw [show (ptr (pc+1)).toNat = address (pc+1) from Nat.mod_eq_of_lt fits] at post
    exact post

private theorem direct {off : BitVec 21}
    (addr : BitVec.ofNat 64 (add (ptr pc).toNat (sx 21 off.toNat)) = ptr dest)
    (model : ∀ words r k, linkedStep rv words i pc r k = k dest (link r pc z)) :
    Sound pc i (.JAL (off, .Regidx z)) where
  step {words s r m domain k exit} fits h ram path := by
    rw [model] at path
    obtain ⟨t, exec, mem, post⟩ := jump_link fits h z (aligned dest)
    refine ⟨t, ?_, Or.inr ⟨_, _, _, post, ram.same mem, path⟩⟩
    change execute_JAL off (.Regidx z) s = _
    rw [jal_eq]
    have next : get_next_pc () s = .ok (ptr (pc+1)) s := read_of_get h.target
    simp only [Bind.bind, EStateM.bind, next, read_of_get h.here, addr, exec]

theorem jump_sound (h : toSail pc (.mk .jump d a b) = some op) :
    Sound pc (.mk .jump d a b) op := by
  unpackOperands
  obtain ⟨_, _, off, addr, rd, zero, rfl⟩ := h
  have : rd = .Regidx 0 := Option.some.inj (zero.symm.trans (by rfl))
  subst rd
  exact direct (lands addr) (fun _ _ _ => rfl)

theorem jal_sound (h : toSail pc (.mk .jal d a b) = some op) :
    Sound pc (.mk .jal d a b) op := by
  unpackOperands
  obtain ⟨_, _, off, addr, _, rd, rfl⟩ := h
  obtain ⟨z, rfl, rfl⟩ := reg_eq rd
  exact direct (lands addr) (fun _ _ _ => rfl)

private theorem indirect {off : BitVec 12}
    (model : ∀ words r k, linkedStep rv words i pc r k =
      dispatch words (jalrTarget (get r x.toNat) (sx 12 off.toNat)) (link r pc z) k) :
    Sound pc i (.JALR (off, .Regidx x, .Regidx z)) where
  step {words s r m domain k exit} fits h ram path := by
    let target := jalrTarget (get r x.toNat) (sx 12 off.toNat)
    rw [model] at path
    change Reaches domain (dispatch words target (link r pc z) k) m exit at path
    have align : target % 4 = 0 := by
      by_cases bad : target % 4 = 0
      · exact bad
      rw [dispatch, if_pos bad] at path
      cases path.result
    have bound : target < 2^64 :=
      Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 2^64-2 < 2^64)
    have hold : (BitVec.ofNat 64 target).toNat % 4 = 0 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, align]
    obtain ⟨t, exec, mem, post⟩ := jump_link fits h z hold
    refine ⟨t, ?_, ?_⟩
    · obtain ⟨base, eq, read⟩ := h.gprs.read x
      change execute_JALR off (.Regidx x) (.Regidx z) s = _
      rw [jalr_eq]
      have next : get_next_pc () s = .ok (ptr (pc+1)) s := read_of_get h.target
      simp only [Bind.bind, EStateM.bind, h.toProfile.elp, next, read, eq]
      exact exec
    · rw [dispatch, if_neg (fun bad => bad align)] at path
      split at path
      · rename_i inside
        have eq : target = address ((target - origin) / 4) := by
          unfold address origin at *
          omega
        rw [eq] at post
        exact Or.inr ⟨_, _, _, post, ram.same mem, path⟩
      · have stop := path.result
        change (Trace.tail target (link r pc z), m) = _ at stop
        obtain ⟨e, rfl⟩ := Prod.mk.inj stop
        obtain ⟨dest, regs⟩ := Trace.tail.inj e
        rw [dest, regs] at post
        exact Or.inl ⟨post, ram.same mem⟩

theorem jalr_sound (h : toSail pc (.mk .jalr d a b) = some op) :
    Sound pc (.mk .jalr d a b) op := by
  unpackOperands
  obtain ⟨_, ra, off, imm, _, rd, rfl⟩ := h
  obtain ⟨x, rfl, rfl⟩ := reg_eq ra
  obtain ⟨z, rfl, rfl⟩ := reg_eq rd
  rw [imm_eq imm]
  exact indirect (fun _ _ _ => rfl)

theorem tail_sound (h : toSail pc (.mk .tail d a b) = some op) :
    Sound pc (.mk .tail d a b) op := by
  unpackOperands
  obtain ⟨_, ra, rd, zero, rfl⟩ := h
  obtain ⟨x, rfl, rfl⟩ := reg_eq ra
  have : rd = .Regidx 0 := Option.some.inj (zero.symm.trans (by rfl))
  subst rd
  exact indirect (fun _ _ _ => rfl)

theorem ret_sound (h : toSail pc (.mk .ret d a b) = some op) :
    Sound pc (.mk .ret d a b) op := by
  unpackOperands
  obtain ⟨_, _, ra, one, rd, zero, rfl⟩ := h
  have : ra = .Regidx 1 := Option.some.inj (one.symm.trans (by rfl))
  subst ra
  have : rd = .Regidx 0 := Option.some.inj (zero.symm.trans (by rfl))
  subst rd
  exact indirect (fun _ _ _ => rfl)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
