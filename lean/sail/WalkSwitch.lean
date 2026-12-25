import WalkMarker

/-! The first packed switch chooses a handler for each byte. A jump to
  the common exit carries SUCCESS_MARKER in a0. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def handler (b : UInt8) : Nat :=
  if b = 0x50 then 115
  else if b = 0xcf then 161
  else match b.toNat / 16 with
    | 2 => 78
    | 5 => 226
    | 8 | 15 => 161
    | 11 => 270
    | _ => 206

/-- The four registers overwritten by the combined debit and switch. -/
def Stable (w t : Registers) :=
  ∀ i, i ≠ 7 → i ≠ 10 → i ≠ 28 → i ≠ 29 → t i = w i

def Selected (text : List Nat) (domain : Nat → Prop) (s : Cpu) (start : Nat)
    (w : Registers) (m : RAM) (offset : Nat) :=
  ∃ cost t, Stable w t ∧ (offset = 161 → t 10 = 2) ∧
    Link.AtPC text domain s cost (start + offset) t m

variable {domain : Nat → Prop} {v w t : Registers} {start fuel : Nat}
  {m : RAM} {s : Cpu} {text : List Nat} {b : UInt8}

theorem Stable.restores (keep : Stable w t) : Restores w t := by
  intro i _ quiet
  simp [volatile] at quiet
  exact keep i (by omega) (by omega) (by omega) (by omega)

theorem Stable.trans (a : Stable v w) (z : Stable w t) : Stable v t :=
  fun i n x y q => (z i n x y q).trans (a i n x y q)

private def tested (w : Registers) := put (put (put w 10 80) 7 207) 10 2

private theorem Dispatch.direct (code : Dispatch (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+63) w m)
    (pool : w 7 ≠ 0) (hdr : w 15 = b.toNat) (direct : b = 0x50 ∨ b = 0xcf) :
    Selected text domain s start w m (handler b) := by
  have test := code.pooled w
  rw [if_neg pool] at test
  have a := hit.then_tail image (by decide) test
  have pass := code.success rv w
  dsimp only at pass
  rw [hdr] at pass
  rcases direct with rfl | rfl
  · rw [if_pos (by decide)] at pass
    exact ⟨_, _, fun _ _ x _ _ => if_neg x, fun e => False.elim ((by decide : handler 80 ≠ 161) e),
      a.then_tail image (by decide) pass⟩
  rw [if_neg (by decide)] at pass
  have c := a.then_tail image (by decide) pass
  have last := code.marker rv (put w 10 (rv.plus 0 80))
  dsimp only at last
  rw [if_pos (show put w 10 (rv.plus 0 80) 15 = rv.plus 0 207 from hdr)] at last
  refine ⟨_, _, ?_, fun _ => rfl, c.then_tail image (by decide) last⟩
  intro i n x _ _
  simp only [put, x, n, ↓reduceIte]

private theorem Dispatch.small (code : Dispatch (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+69) (tested w) m)
    (low : w 14 < 2) : Selected text domain s start w m 206 := by
  have vals (op : Alu) : bucket op (tested w) 7 = op.plus (w 14) (2^64-2) ∧
      bucket op (tested w) 28 = op.plus 0 13 := ⟨rfl, rfl⟩
  have outside : bucket rv (tested w) 28 < bucket rv (tested w) 7 := by
    rw [(vals rv).1, (vals rv).2]
    rcases show w 14 = 0 ∨ w 14 = 1 by omega with eq | eq <;> rw [eq] <;> decide
  have branch := code.index rv (tested w)
  dsimp only at branch
  rw [if_pos outside] at branch
  refine ⟨_, _, ?_, fun e => False.elim ((by decide : 206 ≠ 161) e), hit.then_tail image (by decide) branch⟩
  intro i n x y _
  simp only [bucket, tested, put, n, x, y, ↓reduceIte]

private theorem Dispatch.indirectPath (code : Dispatch (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+69) (tested w) m)
    {i : Fin 14} (upper : w 14 = i.val + 2) (data : Jump domain start m i) :
    Selected text domain s start w m (destination i) := by
  have jump := code.select (i := i) image hit upper data
  refine ⟨_, _, ?_, fun _ => rfl, jump⟩
  intro j n x y _
  simp only [target, bucket, tested, put, n, x, y, ↓reduceIte]

private theorem casesOfHeader (b : UInt8) (skip : b ≠ 0x50 ∧ b ≠ 0xcf) :
    (hi b < 2 ∧ handler b = 206) ∨
      ∃ i : Fin 14, hi b = i.val + 2 ∧ handler b = destination i := by
  exact (show ∀ j : Fin 256, let a := UInt8.ofFin j
    a ≠ 0x50 ∧ a ≠ 0xcf → (hi a < 2 ∧ handler a = 206) ∨
      ∃ i : Fin 14, hi a = i.val + 2 ∧ handler a = destination i by
    decide +kernel) b.toFin skip

theorem Dispatch.packed (code : Dispatch (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+63) w m)
    (pool : w 7 ≠ 0) (hdr : w 15 = b.toNat) (upper : w 14 = hi b)
    (data : Table domain start m) :
    Selected text domain s start w m (handler b) := by
  by_cases direct : b = 0x50 ∨ b = 0xcf
  · exact code.direct image hit pool hdr direct
  have skip := not_or.mp direct
  have pass := code.first image hit pool (by
    rw [hdr]
    exact ⟨fun e => skip.1 (UInt8.toNat_inj.mp e), fun e => skip.2 (UInt8.toNat_inj.mp e)⟩)
  rcases casesOfHeader b skip with ⟨low, dst⟩ | ⟨i, top, dst⟩
  · rw [dst]
    exact code.small image pass (upper ▸ low)
  rw [dst]
  exact code.indirectPath image pass (upper.trans top) (data i)

theorem packed_frame (dir : ReleaseControl.Directory) (current : Option Nat)
    (loops : Nat) (bs : List UInt8) (marked : handler b = 161) :
    ReleaseControl.frame dir current loops b bs = some (.ordinary .success) := by
  have split : b = 0xcf ∨ ((b.toNat / 16 = 8 ∨ b.toNat / 16 = 15) ∧
      b ≠ 0x5c ∧ b ≠ 0x5d ∧ b ≠ 0x5e ∧ b ≠ 0x53 ∧ early b) :=
    (show ∀ j : Fin 256, let a := UInt8.ofFin j
      handler a = 161 → a = 0xcf ∨ ((a.toNat / 16 = 8 ∨ a.toNat / 16 = 15) ∧
        a ≠ 0x5c ∧ a ≠ 0x5d ∧ a ≠ 0x5e ∧ a ≠ 0x53 ∧ early a) by decide +kernel) b.toFin marked
  rcases split with rfl | ⟨top, c, d, e, branch, ok⟩
  · rfl
  rcases top with high | high <;>
    simp [ReleaseControl.frame, high, c, d, e, branch, early_frame b bs ok] <;> rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
