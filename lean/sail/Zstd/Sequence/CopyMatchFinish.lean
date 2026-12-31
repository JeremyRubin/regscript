import Zstd.Sequence.CopyMatchVerifier
import Zstd.Sequence.CopyMatchState

/-! Short copies return directly to the advance setup. The growing
copy reaches it after a linked branch or jump. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.CopyMatch

open Verifier

noncomputable section

variable {domain : Nat → Prop} {s : Cpu} {w t : Registers} {m : RAM} {p d n fuel : Nat}

private theorem Input.finished (h : Input domain w p d n) (active : Active w t p)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+952)
      (put (put t 11 (rv.addWord (t 22) (t 21))) 10 (rv.plus (t 8) 0)) m) :
    Done domain w m s := by
  refine ⟨_,_,?_,?_,?_,hit⟩
  · intro i link quiet free
    have a : i ≠ 10 := by simp [volatile] at quiet; omega
    have b : i ≠ 11 := by simp [volatile] at quiet; omega
    simp only [put,a,b,↓reduceIte]
    exact active.held i link quiet free
  · change rv.plus (t 8) 0 = _
    rw [active.held 8 (by decide) rfl (by decide)]
    exact Nat.mod_eq_of_lt h.out
  change addw (t 22) (t 21) = _
  have := h.total
  rw [active.held 22 (by decide) rfl (by decide),active.len,h.len,addw,
    Nat.mod_eq_of_lt (by omega),sx,if_pos h.total]

theorem Input.doneFrom (h : Input domain w p d n) (active : Active w t p)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+950) t m) : Done domain w m s :=
  h.finished active (hit.then_tail verifier_image (by decide) (finish rv t))

theorem Input.doneBack (h : Input domain w p d n) (active : Active w t p)
    (ready : Ready s t (ptr (ZstdPC.block+950))) (ram : Covers s m domain) : Done domain w m s :=
  h.finished active (started ready ram (by decide) (finish rv t))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.CopyMatch
