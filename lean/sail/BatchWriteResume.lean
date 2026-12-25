import BatchWriteFrame

/-! At the return from write_cell, the visitor either rejects the
  whole argument list or reloads the arity and advances its index
  by exactly one. A host call may have split the Sail run. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open CSource.Charge

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {l : Site} {pc p n d ptr fuel writePC index : Nat}
  {work : Work} {calls : UInt32}
variable {cell : Nat}
variable {back : Cpu} {count reader take : Nat} {arity : UInt8}

def WriteKept (v : Registers) (a m : RAM) :=
  ∀ k, (base v+8 ≤ k ∧ k < base v+24) ∨ (base v+72 ≤ k ∧ k < base v+176) → a k = m k

theorem AtWrite.resume
    (arg : AtWrite text domain s l cell v pc d index ptr p n m w)
    (code : Payment (loadLinked text 0) l writePC) (image : Link.Image text)
    (ops : ArgumentCode text l reader take)
    (hit : Link.AtPC text domain back fuel (l.start+95) t a)
    (preserved : Preserved w t) (kept : WriteKept v a m)
    (remaining : index + (count+1) = arity.toNat)
    (field : Field domain v 1 (ptr+26)) (value : readLE a 1 (ptr+26) = arity.toNat) :
    if t 10 = 0 then CallResult text domain back v pc a false
    else ∃ u, Iteration text domain back l v pc d ptr (fuel+1+3) count arity u a := by
  have held : Fixed w t := fun i quiet _ => preserved i quiet
  have active := (arg.active.move held).store kept
  have test := code.status t
  split
  · rename_i zero
    rw [if_neg (fun ne => ne zero)] at test
    have stop := hit.then_tail image (by decide) test
    obtain ⟨_, saved, status, done⟩ := active.reject image ops.ids ops.pop
      (stop.then_tail image (by decide) (code.failure t))
    exact ⟨_, _, saved, status, done⟩
  rename_i nonzero
  rw [if_pos nonzero] at test
  have whereAt : t 26 = ptr := (preserved 26 rfl).trans arg.descriptor
  have idx : t 22 = index := (preserved 22 rfl).trans arg.next
  exact ops.loop.advance image (hit.then_tail image (by decide) test) active whereAt
    (by rw [idx]; exact remaining) field value

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
