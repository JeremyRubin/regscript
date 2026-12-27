import WalkMarker

/-! The first packed switch chooses a handler for each byte. A jump to
  the common exit carries SUCCESS_MARKER in a0. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def handler (b : UInt8) : Nat :=
  if b = 0x50 then 60
  else if b = 0xcf then 440
  else match b.toNat / 16 with
    | 2 => 80
    | 5 => 165
    | 8 | 15 => 440
    | 11 => 217
    | _ => 145

/-- The repeat guard runs before the nibble split. Only the full
  dispatch needs the saved machine pointer and low nibble. -/
def prepared (w : Registers) (b : UInt8) :=
  if b = 0x50 then put w 13 80
  else if b = 0xcf then tested rv w
  else bucket rv (tested rv w)

def fetched (v : Registers) (p len : Nat) (b : UInt8) (bs : List UInt8) :=
  prepared (readRegs v p len b bs) b

def Stable (w t : Registers) :=
  ∀ i, i ≠ 7 → i ≠ 28 → (i = 15 → w 14 ≠ 80) → t i = w i

def Selected (text : List Nat) (domain : Nat → Prop) (s : Cpu) (start : Nat)
    (w : Registers) (m : RAM) (offset : Nat) :=
  ∃ cost t, Stable w t ∧ (offset = 440 → t 10 = 2) ∧
    Link.AtPC text domain s cost (start + offset) t m

variable {domain : Nat → Prop} {v w t : Registers} {start fuel : Nat}
  {m : RAM} {s : Cpu} {text : List Nat} {b : UInt8}

theorem Stable.restores (keep : Stable w t) : Restores w t := by
  intro i _ quiet
  simp [volatile] at quiet
  exact keep i (by omega) (by omega) (by omega)

theorem Stable.trans (a : Stable v w) (z : Stable w t) : Stable v t := by
  intro i n x y
  have hdr : w 14 = v 14 := a 14 (by decide) (by decide) (by omega)
  exact (z i n x (by rw [hdr]; exact y)).trans (a i n x y)

private theorem Dispatch.direct (code : Dispatch (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+58) w m)
    (hdr : w 14 = b.toNat) (direct : b = 0x50 ∨ b = 0xcf) :
    Selected text domain s start (prepared w b) m (handler b) := by
  have pass := code.success rv w
  dsimp only at pass
  rw [hdr] at pass
  rcases direct with rfl | rfl
  · rw [if_neg (by decide)] at pass
    exact ⟨_, _, fun _ _ _ _ => rfl, fun e => False.elim ((by decide : handler 80 ≠ 440) e),
      hit.then_tail image (by decide) pass⟩
  rw [if_pos (by decide)] at pass
  have c := hit.then_tail image (by decide) pass
  have last := code.marker rv (put w 13 (rv.plus 0 80))
  dsimp only at last
  rw [if_pos (show put w 13 (rv.plus 0 80) 14 = rv.plus 0 207 from hdr)] at last
  exact ⟨_, _, fun _ _ _ _ => rfl, fun _ => rfl, c.then_tail image (by decide) last⟩

private theorem Dispatch.small (code : Dispatch (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+69) (tested rv w) m)
    (low : rv.right (w 14) 4 < 2) : Selected text domain s start (bucket rv (tested rv w)) m 145 := by
  have vals (op : Alu) : bucket op (tested rv w) 7 = op.plus (op.right (w 14) 4) (2^64-2) ∧
      bucket op (tested rv w) 28 = op.plus 0 13 := ⟨rfl, rfl⟩
  have outside : bucket rv (tested rv w) 28 < bucket rv (tested rv w) 7 := by
    rw [(vals rv).1, (vals rv).2]
    rcases show rv.right (w 14) 4 = 0 ∨ rv.right (w 14) 4 = 1 by omega with eq | eq <;> rw [eq] <;> decide
  have branch := code.index rv (tested rv w)
  dsimp only at branch
  rw [if_pos outside] at branch
  refine ⟨_, _, ?_, fun e => False.elim ((by decide : 145 ≠ 440) e), hit.then_tail image (by decide) branch⟩
  exact fun _ _ _ _ => rfl

private theorem Dispatch.indirectPath (code : Dispatch (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+69) (tested rv w) m)
    {i : Fin 14} (upper : rv.right (w 14) 4 = i.val + 2) (data : Jump domain start m i) :
    Selected text domain s start (bucket rv (tested rv w)) m (destination i) := by
  have jump := code.select (i := i) image hit upper data
  refine ⟨_, _, ?_, fun _ => rfl, jump⟩
  intro j n x _
  simp only [target, put, n, x, ↓reduceIte]

private theorem casesOfHeader (b : UInt8) (skip : b ≠ 0x50 ∧ b ≠ 0xcf) :
    (hi b < 2 ∧ handler b = 145) ∨
      ∃ i : Fin 14, hi b = i.val + 2 ∧ handler b = destination i := by
  exact (show ∀ j : Fin 256, let a := UInt8.ofFin j
    a ≠ 0x50 ∧ a ≠ 0xcf → (hi a < 2 ∧ handler a = 145) ∨
      ∃ i : Fin 14, hi a = i.val + 2 ∧ handler a = destination i by
    decide +kernel) b.toFin skip

theorem Dispatch.packed (code : Dispatch (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+58) w m)
    (hdr : w 14 = b.toNat)
    (data : Table domain start m) :
    Selected text domain s start (prepared w b) m (handler b) := by
  by_cases direct : b = 0x50 ∨ b = 0xcf
  · exact code.direct image hit hdr direct
  have skip := not_or.mp direct
  rw [prepared, if_neg skip.1, if_neg skip.2]
  have upper : rv.right (w 14) 4 = hi b := by rw [hdr]; rfl
  have pass := code.first image hit (by
    rw [hdr]
    exact ⟨fun e => skip.1 (UInt8.toNat_inj.mp e), fun e => skip.2 (UInt8.toNat_inj.mp e)⟩)
  rcases casesOfHeader b skip with ⟨low, dst⟩ | ⟨i, top, dst⟩
  · rw [dst]
    exact code.small image pass (show rv.right (w 14) 4 < 2 by rw [upper]; exact low)
  rw [dst]
  exact code.indirectPath image pass (upper.trans top) (data i)

theorem packed_frame (dir : ReleaseControl.Directory) (current : Option Nat)
    (loops : Nat) (bs : List UInt8) (marked : handler b = 440) :
    ReleaseControl.frame dir current loops b bs = some (.ordinary .success) := by
  have split : b = 0xcf ∨ ((b.toNat / 16 = 8 ∨ b.toNat / 16 = 15) ∧
      b ≠ 0x5c ∧ b ≠ 0x5d ∧ b ≠ 0x5e ∧ b ≠ 0x53 ∧ early b) :=
    (show ∀ j : Fin 256, let a := UInt8.ofFin j
      handler a = 440 → a = 0xcf ∨ ((a.toNat / 16 = 8 ∨ a.toNat / 16 = 15) ∧
        a ≠ 0x5c ∧ a ≠ 0x5d ∧ a ≠ 0x5e ∧ a ≠ 0x53 ∧ early a) by decide +kernel) b.toFin marked
  rcases split with rfl | ⟨top, c, d, e, branch, ok⟩
  · rfl
  rcases top with high | high <;>
    simp [ReleaseControl.frame, high, c, d, e, branch, early_frame b bs ok] <;> rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
