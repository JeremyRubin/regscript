import WalkDescriptorLoop

/-! The descriptor pass uses s7 and s8 for constants. It keeps the
  original program length and the base of the deque state live. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel dest pc reader slot i j n value size : Nat}
  {xs ys tail : ReleaseDirectory.Wire} {b : Compute.Byte}
  {result : Option (Nat × ReleaseDirectory.Wire)} {word byte addr : Nat}
  {program : List UInt8} {dir : ReleaseControl.Directory}
  {field : ReleaseDirectory.Descriptor} {fields : List ReleaseDirectory.Descriptor}
variable {first : Bool} {part : FieldPart}
variable {lo hi : Compute.Byte}
variable {answer : Option (ReleaseDirectory.Descriptor × ReleaseDirectory.Wire)}
variable {caller : Registers} {total : Nat}

def FieldSaved (w t : Registers) :=
  ∀ k, volatile k = false → k ∉ [1,18,19,21,22,23,24] → t k = w k

theorem FieldSaved.refl (w : Registers) : FieldSaved w w := fun _ _ _ => rfl

theorem FieldSaved.ofRestores (same : Restores w t) : FieldSaved w t :=
  fun k quiet free => same k (by intro eq; subst k; exact free (by decide)) quiet

theorem FieldSaved.write (same : FieldSaved w t) (k value : Nat)
    (ok : volatile k = true ∨ k ∈ [1,18,19,21,22,23,24]) : FieldSaved w (put t k value) := by
  intro j quiet free
  have ne : j ≠ k := by
    rintro rfl
    exact free (ok.resolve_left (by simp [quiet]))
  rw [put, if_neg ne]
  exact same j quiet free

theorem FieldSaved.trans (a : FieldSaved w t) (b : FieldSaved t u) : FieldSaved w u :=
  fun k quiet free => (b k quiet free).trans (a k quiet free)

theorem FieldSaved.frame (same : FieldSaved w t) (before : DequeFrame domain v w caller pc m) :
    DequeFrame domain v t caller pc m := by
  refine ⟨(same 2 rfl (by decide)).trans before.sp, before.top, before.room, before.link,
    ?_, before.saved⟩
  intro k quiet sp free
  have skip : k ∉ [1,18,19,21,22,23,24] := by
    simp [dequeSlots] at free
    simp
    omega
  exact (same k quiet skip).trans (before.fixed k quiet sp free)

theorem FieldSaved.args (same : FieldSaved w t) (before : TableArgs domain v w)
    (hit : Link.AtPC text domain s fuel pc t a) : TableArgs domain v t := by
  refine ⟨⟨?_, (same 2 rfl (by decide)).trans before.sp,
    (same 8 rfl (by decide)).trans before.machine, before.state⟩, before.stack, ?_⟩
  · intro k
    by_cases physical : 0 < k ∧ k < 32
    · obtain ⟨_, _, entry, _⟩ := hit
      obtain ⟨word, eq, _⟩ := entry.gprs ⟨k-1, by omega⟩
      change word.toNat = t (k-1+1) at eq
      rw [Nat.sub_add_cancel physical.1] at eq
      rw [← eq]
      exact word.isLt
    rw [same k (by simp [volatile]; omega) (by simp; omega)]
    exact before.fits k
  rw [same 20 rfl (by decide)]
  exact before.base

structure FieldIndex (v w : Registers) (i n total : Nat) : Prop where
  count : w 19 = total
  active : n ≠ 0 → Position v w false i ∧ w 18 = n

theorem FieldIndex.after (index : FieldIndex v w i n total) (same : Restores w t) :
    FieldIndex v t i n total := by
  refine ⟨(same 19 (by decide) rfl).trans index.count, ?_⟩
  intro more
  obtain ⟨pos, left⟩ := index.active more
  exact ⟨pos.after same, (same 18 (by decide) rfl).trans left⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
