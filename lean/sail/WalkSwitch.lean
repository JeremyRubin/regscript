import WalkMarker

/-! The first packed switch chooses a handler for each byte. A jump to
  the common exit carries SUCCESS_MARKER in a0. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

abbrev extended (b : UInt8) := hi b = 6 ∨ b = 0x5f ∨ b = 0xcf ∨ hi b = 1

def handler (b : UInt8) : Nat :=
  if b = 0x50 then 62
  else if extended b then 149
  else match b.toNat / 16 with
    | 2 => 89
    | 5 => 179
    | 8 => 234
    | 15 => 170
    | 11 => 241
    | 13 => 212
    | _ => 215

/-- The repeat guard runs before the nibble split. Only the full
  dispatch needs the saved machine pointer and low nibble. -/
def prepared (w : Registers) (b : UInt8) :=
  if b = 0x50 then put w 13 80
  else if extended b then tested rv w
  else if hi b < 2 then bucket rv (tested rv w)
  else put (bucket rv (tested rv w)) 10 2

def fetched (v : Registers) (p len : Nat) (b : UInt8) (bs : List UInt8) :=
  prepared (readRegs v p len b bs) b

def Stable (w t : Registers) :=
  ∀ i, i ≠ 14 → (i = 11 → w 15 = 80) → (i = 16 → w 15 ≠ 80) → t i = w i

def Selected (text : List Nat) (domain : Nat → Prop) (s : Cpu) (start : Nat)
    (w : Registers) (m : RAM) (offset : Nat) :=
  ∃ cost t, Stable w t ∧ (offset = 170 → t 10 = 2) ∧
    Link.AtPC text domain s cost (start + offset) t m

variable {domain : Nat → Prop} {v w t : Registers} {start fuel : Nat}
  {m : RAM} {s : Cpu} {text : List Nat} {b : UInt8}

theorem Stable.restores (keep : Stable w t) : Restores w t := by
  intro i _ quiet
  simp [volatile] at quiet
  exact keep i (by omega) (by omega) (by omega)

theorem Stable.trans (a : Stable v w) (z : Stable w t) : Stable v t := by
  intro i n x y
  have hdr : w 15 = v 15 := a 15 (by decide) (by omega) (by omega)
  exact (z i n (by rw [hdr]; exact x) (by rw [hdr]; exact y)).trans (a i n x y)

private theorem Dispatch.extension (code : Dispatch (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+60) w m)
    (hdr : w 15 = b.toNat) (skip : b ≠ 0x50) (ext : extended b) :
    Selected text domain s start (tested rv w) m 149 := by
  have pass := code.success rv w
  dsimp only at pass
  rw [if_pos (show w 15 ≠ rv.plus 0 80 by rw [hdr]; exact fun e => skip (UInt8.toNat_inj.mp e))] at pass
  have nz : ∀ i, (i = 11 → tested rv w 15 = 80) → i ≠ 11 := by
    intro i h eq
    have bad : w 15 = 80 := h eq
    exact skip (UInt8.toNat_inj.mp (hdr.symm.trans bad))
  have pass₁ := hit.then_tail image (by decide) pass
  let t := splitFamily rv (put w 13 (rv.plus 0 80))
  have j := code.join rv (put w 13 (rv.plus 0 80))
  dsimp only at j
  by_cases j₁ : t 16 = t 11
  · rw [if_pos j₁] at j
    refine ⟨_, _, ?_, by omega, pass₁.then_tail image (by decide) j⟩
    intro i _ h _
    by_cases k : i = 13 <;> simp [tested, splitFamily, put, nz i h, k]
  rw [if_neg j₁] at j
  have pass₂ := pass₁.then_tail image (by decide) j
  let u := put t 11 (rv.plus 0 95)
  have tr := code.trim rv t
  dsimp only at tr
  by_cases j₂ : u 15 = u 11
  · rw [if_pos j₂] at tr
    refine ⟨_, _, ?_, by omega, pass₂.then_tail image (by decide) tr⟩
    intro i _ h _
    by_cases k : i = 13 <;> simp [t, tested, splitFamily, put, nz i h, k]
  rw [if_neg j₂] at tr
  have pass₃ := pass₂.then_tail image (by decide) tr
  let x := put u 11 (rv.plus 0 207)
  have ld := code.loadPath rv u
  dsimp only at ld
  by_cases j₃ : x 15 = x 11
  · rw [if_pos j₃] at ld
    refine ⟨_, _, ?_, by omega, pass₃.then_tail image (by decide) ld⟩
    intro i _ h _
    by_cases k : i = 13 <;> simp [u, t, tested, splitFamily, put, nz i h, k]
  rw [if_neg j₃] at ld
  have pass₄ := pass₃.then_tail image (by decide) ld
  let y := put x 11 (rv.plus 0 1)
  have st := code.stream rv x
  dsimp only at st
  have j₄ : y 16 = y 11 := by
    change rv.right (w 15) 4 ≠ 6 at j₁
    change w 15 ≠ 95 at j₂
    change w 15 ≠ 207 at j₃
    change rv.right (w 15) 4 = 1
    rw [hdr] at j₁ j₂ j₃ ⊢
    rcases ext with e | rfl | rfl | e
    · exact False.elim (j₁ e)
    · exact False.elim (j₂ rfl)
    · exact False.elim (j₃ rfl)
    · exact e
  rw [if_pos j₄] at st
  refine ⟨_, _, ?_, by omega, pass₄.then_tail image (by decide) st⟩
  intro i _ h _
  by_cases k : i = 13 <;> simp [x, u, t, tested, splitFamily, put, nz i h, k]

private theorem Dispatch.small (code : Dispatch (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+78) (tested rv w) m)
    (low : rv.right (w 15) 4 < 2) : Selected text domain s start (bucket rv (tested rv w)) m 215 := by
  have vals (op : Alu) : bucket op (tested rv w) 10 = op.plus (rv.right (w 15) 4) (2^64-2) ∧
      bucket op (tested rv w) 11 = op.plus 0 13 := ⟨rfl, rfl⟩
  have outside : bucket rv (tested rv w) 11 < bucket rv (tested rv w) 10 := by
    rw [(vals rv).1, (vals rv).2]
    rcases show rv.right (w 15) 4 = 0 ∨ rv.right (w 15) 4 = 1 by omega with eq | eq <;> rw [eq] <;> decide
  have branch := code.index rv (tested rv w)
  dsimp only at branch
  rw [if_pos outside] at branch
  refine ⟨_, _, ?_, fun e => False.elim ((by decide : 215 ≠ 170) e), hit.then_tail image (by decide) branch⟩
  exact fun _ _ _ _ => rfl

private theorem Dispatch.indirectPath (code : Dispatch (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+78) (tested rv w) m)
    {i : Fin 14} (upper : rv.right (w 15) 4 = i.val + 2) (data : Jump domain start m i)
    (skip : w 15 ≠ 80) :
    Selected text domain s start (put (bucket rv (tested rv w)) 10 2) m (destination i) := by
  have jump := code.select (i := i) image hit upper data
  refine ⟨_, _, ?_, fun _ => rfl, jump⟩
  intro j n x _
  have ne : j ≠ 11 := fun e => skip (x e)
  by_cases k : j = 10 <;> simp only [target, put, ne, k, ↓reduceIte] <;> rfl

private theorem casesOfHeader (b : UInt8) (skip : b ≠ 0x50 ∧ ¬ extended b) :
    (hi b < 2 ∧ handler b = 215) ∨
      ∃ i : Fin 14, hi b = i.val + 2 ∧ handler b = destination i := by
  exact (show ∀ j : Fin 256, let a := UInt8.ofFin j
    a ≠ 0x50 ∧ ¬ extended a → (hi a < 2 ∧ handler a = 215) ∨
      ∃ i : Fin 14, hi a = i.val + 2 ∧ handler a = destination i by
    decide +kernel) b.toFin skip

theorem Dispatch.packed (code : Dispatch (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+60) w m)
    (hdr : w 15 = b.toNat)
    (data : Table domain start m) :
    Selected text domain s start (prepared w b) m (handler b) := by
  by_cases rep : b = 0x50
  · subst b
    have pass := code.success rv w
    dsimp only at pass
    rw [if_neg (show ¬w 15 ≠ rv.plus 0 80 from fun ne => ne hdr)] at pass
    exact ⟨_, _, fun _ _ _ _ => rfl, fun e => False.elim ((by decide : handler 80 ≠ 170) e),
      hit.then_tail image (by decide) pass⟩
  by_cases ext : extended b
  · rw [prepared, if_neg rep, if_pos ext, handler, if_neg rep, if_pos ext]
    exact code.extension image hit hdr rep ext
  rw [prepared, if_neg rep, if_neg ext]
  have upper : rv.right (w 15) 4 = hi b := by rw [hdr]; rfl
  have skip : w 15 ≠ 80 := fun e => rep (UInt8.toNat_inj.mp (hdr.symm.trans e))
  have pass := code.first image hit (by
    rw [upper, hdr]
    simp only [extended, not_or] at ext
    exact ⟨fun e => rep (UInt8.toNat_inj.mp e), ext.1,
      fun e => ext.2.1 (UInt8.toNat_inj.mp e),
      fun e => ext.2.2.1 (UInt8.toNat_inj.mp e), ext.2.2.2⟩)
  rcases casesOfHeader b ⟨rep,ext⟩ with ⟨low, dst⟩ | ⟨i, top, dst⟩
  · rw [dst, if_pos low]
    exact code.small image pass (show rv.right (w 15) 4 < 2 by rw [upper]; exact low)
  rw [dst, if_neg (show ¬ hi b < 2 by omega)]
  exact code.indirectPath image pass (upper.trans top) (data i) skip

theorem packed_frame (dir : ReleaseControl.Directory) (current : Option Nat)
    (loops : Nat) (bs : List UInt8) (marked : handler b = 170) :
    ReleaseControl.frame dir current loops b bs = some (.ordinary .success) := by
  have split : ((b.toNat / 16 = 8 ∨ b.toNat / 16 = 15) ∧
      b ≠ 0x5c ∧ b ≠ 0x5d ∧ b ≠ 0x5e ∧ b ≠ 0x53 ∧ early b) :=
    (show ∀ j : Fin 256, let a := UInt8.ofFin j
      handler a = 170 → ((a.toNat / 16 = 8 ∨ a.toNat / 16 = 15) ∧
        a ≠ 0x5c ∧ a ≠ 0x5d ∧ a ≠ 0x5e ∧ a ≠ 0x53 ∧ early a) by decide +kernel) b.toFin marked
  rcases split with ⟨top, c, d, e, branch, ok⟩
  rcases top with high | high <;>
    simp [ReleaseControl.frame, high, c, d, e, branch, early_frame b bs ok] <;> rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
