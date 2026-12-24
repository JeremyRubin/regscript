import Execution.Run

/-! Both outcomes of every conditional branch used by the pure leaves.
The target equation checks relocation to the linked byte address. -/
namespace RegScript.RV64.SailProof

open LeanRV64D LeanRV64D.Defs LeanRV64D.Functions

noncomputable section

variable {pc dest : Nat} {off : BitVec 13} {a b : Index}

private theorem ptr_aligned (q : Nat) : (ptr q).toNat % 4 = 0 := by
  rw [ptr, BitVec.toNat_ofNat]
  unfold address origin
  omega

def Lands (pc dest : Nat) (off : BitVec 13) : Prop :=
  BitVec.ofNat 64 (rv.plus (ptr pc).toNat (rv.signed 13 off.toNat)) = ptr dest

private theorem branch_rule {op : instruction} {i : Insn} {take : Nat → Nat → Bool}
    (exec : execute_subset op = branch (.Regidx a) (.Regidx b) off take)
    (lands : Lands pc dest off) (ne : i ≠ retInsn)
    (model : ∀ r k, step rv i pc r k =
      if take (get r a.toNat) (get r b.toNat) then k dest r else k (pc+1) r) :
    Correct pc op i where
  effect {s r} h _ := by
    obtain ⟨x, hx, rx⟩ := h.gprs.read a
    obtain ⟨y, hy, ry⟩ := h.gprs.read b
    unfold Lands at lands
    cases test : take (get r a.toNat) (get r b.toNat) with
    | false =>
      refine ⟨s, ?_, rfl, ?_⟩
      · simp only [exec, branch, Bind.bind, EStateM.bind, rx, ry, hx, hy,
          Pure.pure, EStateM.pure, test]
        rfl
      · rw [Successor, if_neg ne]
        exact ⟨_, _, h, fun _ _ => rfl, fun k => by rw [model, test]; rfl⟩
    | true =>
      refine ⟨setReg s .nextPC (ptr dest), ?_, rfl, ?_⟩
      · simp only [exec, branch, Bind.bind, EStateM.bind, rx, ry, hx, hy,
          Pure.pure, EStateM.pure, test, if_true, read_of_get h.here, lands]
        exact h.toProfile.jump (ptr dest) (ptr_aligned dest)
      · rw [Successor, if_neg ne]
        exact ⟨_, _, h.toReady.stage (ptr dest), fun _ _ => rfl,
          fun k => by rw [model, test]; rfl⟩

theorem beq_rule (lands : Lands pc dest off) :
    Correct pc (.BTYPE (off, .Regidx b, .Regidx a, .BEQ))
      (.mk .beq dest a.toNat b.toNat) :=
  branch_rule (beq_eq (.Regidx a) (.Regidx b) off) lands (by intro e; cases e)
    (by intros; simp [step])

theorem bltu_rule (lands : Lands pc dest off) :
    Correct pc (.BTYPE (off, .Regidx b, .Regidx a, .BLTU))
      (.mk .bltu dest a.toNat b.toNat) :=
  branch_rule (bltu_eq (.Regidx a) (.Regidx b) off) lands (by intro e; cases e)
    (by intros; simp [step])

theorem bgeu_rule (lands : Lands pc dest off) :
    Correct pc (.BTYPE (off, .Regidx b, .Regidx a, .BGEU))
      (.mk .bgeu dest a.toNat b.toNat) :=
  branch_rule (bgeu_eq (.Regidx a) (.Regidx b) off) lands (by intro e; cases e)
    (by intros; simp [step])

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
