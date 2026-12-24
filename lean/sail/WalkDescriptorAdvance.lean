import WalkDescriptorIndex

/-! After a non-leading row the machine decrements the remaining count.
  The one-past pointer on the last iteration is never dereferenced. -/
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

private theorem bumpFacts (op : Alu) (w : Registers) :
    let t := bumpField op w
    FieldSaved w t ∧ t 18 = op.plus (w 18) (2^64-1) ∧
      t 21 = op.plus (w 21) 32 ∧ t 19 = w 19 ∧
      t 22 = w 22 ∧ t 23 = w 23 ∧ t 24 = w 24 :=
  ⟨((FieldSaved.refl w).write 18 _ (by decide)).write 21 _ (by decide),
    rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem DescriptorLoop.advance (code : DescriptorLoop (loadLinked text 0) site)
    (image : Link.Image text) (bounds : FieldBounds domain v origin len)
    (index : FieldIndex v w i (n+1) total) (small : i+(n+1) ≤ 255)
    (hit : Link.AtPC text domain s fuel (site+72) w m) :
    ∃ t, Link.AtPC text domain s (fuel+3) (fieldPC site n) t m ∧
      FieldSaved w t ∧ FieldIndex v t (i+1) n total := by
  obtain ⟨p, remaining⟩ := index.active (Nat.succ_ne_zero n)
  obtain ⟨slot, limit, full, ones⟩ := p.later rfl
  obtain ⟨same, left, cursor, count, tag, mask, high⟩ := bumpFacts rv w
  have := bounds.room
  rw [remaining, show rv.plus (n+1) (2^64-1) = n by
      change (n+1+(2^64-1)) % 2^64 = n
      omega] at left
  rw [slot, show rv.plus (row v i+26) 32 = row v (i+1)+26 by
      rw [row_succ]
      exact (Nat.mod_eq_of_lt (show row v i+26+32 < 2^64 by unfold row; omega)).trans
        (by omega)] at cursor
  refine ⟨_, ?_, same, count.trans index.count, ?_⟩
  · apply hit.then_tail image (by decide)
    rw [code.next, fieldPC]
    dsimp only
    rw [left]
    split <;> rfl
  intro more
  refine ⟨⟨(same 2 rfl (by decide)).trans p.sp, ?_, by omega, by simp, ?_⟩, left⟩
  · rw [same 20 rfl (by decide)]
    exact p.wordSlot
  exact fun _ => ⟨cursor, tag.trans limit, mask.trans full, high.trans ones⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
