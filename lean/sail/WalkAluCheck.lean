import WalkAluFields

/-! Reject Boolean holes only for executed Boolean instructions. -/
namespace RegScript.RV64.SailProof.WalkBatch.Grouped

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site byte fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b x y : UInt8}

variable {e : Nat}

/-- The guard either passes both selectors through to the ordinal
remap or jumps to the epilogue with an INVALID result. -/
def Checked (text : List Nat) (domain : Nat → Prop) (s : Cpu) (site : Nat) (w : Registers)
    (a : RAM) (e : Nat) (x y : UInt8) :=
  ∃ n t, Preserved w t ∧
    ((valid e (lhs e x) (rhs e y) ∧ t 10 = e ∧ t 12 = lhs e x ∧ t 11 = rhs e y ∧
        Link.AtPC text domain s n (site+56) t a) ∨
     (¬ valid e (lhs e x) (rhs e y) ∧ t 10 = 0 ∧ Link.AtPC text domain s n (site+78) t a))

theorem ExecCode.rightCheck (code : ExecCode (loadLinked text 0) site) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site+51) u a)
    (kept : Preserved w u) (limit : u 15 = 18) (word : u 10 = e)
    (left : u 12 = lhs e x) (right : u 11 = rhs e y) (group : u 13 = e % 16 * 8)
    (mode : 8 ≤ e / 256) (good : ¬ (18 ≤ lhs e x ∧ lhs e x ≤ 23)) :
    Checked text domain s site w a e x y := by
  have test := code.right u
  split at test <;> rename_i h
  · exact ⟨_, _, kept, .inl ⟨.inr ⟨good, by omega⟩, word, left, right,
      hit.then_tail image (by decide) test⟩⟩
  have next := hit.then_tail image (by decide) test
  have last := code.rightGroup u
  have saved := kept.trans (Preserved.put_reg u 14 24 rfl)
  have : rhs e y = e % 16 * 8 + y.toNat % 8 := rfl
  split at last <;> rename_i g
  · exact ⟨_, _, saved, .inl ⟨.inr ⟨good, by omega⟩, word, left, right,
      next.then_tail image (by decide) last⟩⟩
  have reject := (next.then_tail image (by decide) last).then_tail image (by decide) (code.reject _)
  refine ⟨_, _, saved.trans (Preserved.put_reg _ 10 0 rfl), .inr ⟨?_, rfl, reject⟩⟩
  unfold valid
  omega

theorem ExecCode.check (code : ExecCode (loadLinked text 0) site) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site+46) w a) (spec : Fields w e x y) :
    Checked text domain s site w a e x y := by
  obtain ⟨word, mode, left, right, lg, rg⟩ := spec
  have test := code.boolean w
  split at test <;> rename_i h
  · exact ⟨_, _, .refl _, .inl ⟨.inl (by omega), word, left, right,
      hit.then_tail image (by decide) test⟩⟩
  have next := hit.then_tail image (by decide) test
  have threshold := code.left w
  have saved := Preserved.put_reg w 15 18 rfl
  split at threshold <;> rename_i l
  · exact code.rightCheck image (next.then_tail image (by decide) threshold) saved
      rfl word left right rg (by omega) (by omega)
  have branch := next.then_tail image (by decide) threshold
  have group := code.leftGroup (put w 15 18)
  have keep := saved.trans (Preserved.put_reg _ 16 24 rfl)
  change (put w 15 18) 14 = _ at lg
  have bounds : (put w 15 18) 14 ≤ lhs e x ∧ lhs e x < (put w 15 18) 14 + 8 := by
    rw [lg]; unfold lhs; omega
  split at group <;> rename_i g
  · have reject := (branch.then_tail image (by decide) group).then_tail image
      (by decide) (code.reject _)
    refine ⟨_, _, keep.trans (Preserved.put_reg _ 10 0 rfl), .inr ⟨?_, rfl, reject⟩⟩
    unfold valid
    unfold lhs at *
    omega
  exact code.rightCheck image (branch.then_tail image (by decide) group) keep
    rfl word left right rg (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Grouped
