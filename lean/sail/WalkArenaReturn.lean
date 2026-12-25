import WalkArenaOutcome

/-! Resume from either allocator link with an arbitrary ABI-compliant
  register file. Only a nonnull pointer reaches the cursor setup. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}

variable {zero : Bool} {p : Nat}

private def ownedRegs (op : Alu) (w : Registers) :=
  put (put w 9 (op.plus (w 10) 0)) 22 (op.plus (w 10) 0)

private theorem ownedValues (op : Alu) (w : Registers) (regs : ArenaRegs w workspace count) :
    let t := ownedRegs op w
    Steady w t ∧ ArenaRegs t workspace count ∧ t 9 = op.plus (w 10) 0 ∧
      t 22 = op.plus (w 10) 0 := by
  refine ⟨?_, ⟨regs.base, regs.offset, regs.cursors⟩, rfl, rfl⟩
  intro k _ _ a _ _ _ b
  simp only [ownedRegs, put, a, b, ↓reduceIte]

private theorem allocBranch (code : ArenaChoice (loadLinked text 0) site)
    (image : Link.Image text) (ready : Ready s w (ptr (allocLink site zero))) (ram : Covers s m domain) :
    ∃ fuel, Link.AtPC text domain s fuel (if w 10 ≠ 0 then site+179 else site+167)
      (ownedRegs rv w) m := by
  cases zero with
  | false =>
    refine ⟨3, ?_⟩
    apply image.segment (by decide) ready ram
    change Link.Reaches _ (runSegment _ _ 3 (site+164) w) _ _
    rw [code.check]
    split <;> exact Link.Reaches.tail _ _ _ _
  | true =>
    have skip : Link.AtPC text domain s 1 (site+164) w m := by
      apply image.segment (by decide) ready ram
      change Link.Reaches _ (runSegment _ _ 1 (site+58) w) _ _
      rw [code.skip]
      exact Link.Reaches.tail _ _ _ _
    refine ⟨1+3, ?_⟩
    apply skip.then_tail image (by decide)
    rw [code.check]
    split <;> rfl

theorem ArenaChoice.returned (code : ArenaChoice (loadLinked text 0) site)
    (image : Link.Image text) (ready : Ready s t (ptr (allocLink site zero))) (ram : Covers s m domain)
    (regs : ArenaRegs w workspace count) (saved : Restores w t) (result : t 10 = p)
    (fits : p < 2^64) :
    ∃ fuel u, Link.AtPC text domain s fuel (if p ≠ 0 then site+179 else site+167) u m ∧
      Steady w u ∧ ArenaRegs u workspace count ∧ u 9 = p ∧ u 22 = p := by
  obtain ⟨fuel, hit⟩ := allocBranch code image ready ram
  obtain ⟨same, keep, owned, storage⟩ := ownedValues rv t (regs.after saved)
  have copy : rv.plus (t 10) 0 = p := by rw [result]; exact Nat.mod_eq_of_lt fits
  rw [result] at hit
  exact ⟨fuel, _, hit, (Steady.ofRestores saved).trans same, keep, owned.trans copy, storage.trans copy⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
