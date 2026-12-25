import ExecHashVectorCall
import ExecHashWrite
import Link.Digest

/-! The writer borrows the requested prefix of a successful digest.
  The two counter stores lie above the stack buffer. A failed callback
  may change the buffer, but the failure path never reads it. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch.Preflight

variable {domain : Nat → Prop} {text : List Nat} {v w t : Registers} {s : Cpu} {m a : RAM}
  {pc start writer user n blocks width p : Nat} {reply : Bytes}

theorem SourceOp.Borrow.take (value : SourceOp.Borrow domain m p reply) (len : Nat) :
    SourceOp.Borrow domain m p (reply.take len) := by
  have := value.room
  refine ⟨by rw [List.length_take]; omega,
    fun i lo hi => value.mapped i lo (by rw [List.length_take] at hi; omega), ?_⟩
  intro i b found
  have := (List.getElem?_eq_some_iff.mp found).choose
  rw [List.length_take] at this
  rw [List.getElem?_take, if_pos (by omega)] at found
  exact value.bytes i b found

namespace HashOp

theorem VectorCallCode.result (code : VectorCallCode (loadLinked text 0) start writer)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (req : VectorRequest domain v w pc m start user n blocks)
    (ready : Ready s t (ptr (start+255))) (mem : Covers s a domain) (held : Restores w t)
    (status : t 10 = (decide (reply.length = 32)).toNat)
    (changes : Link.outputRAM m (base v+136) 32 reply a)
    (len : readLE m 1 (base v+1192) = width) (bound : width ≤ 32)
    (above : v 2 ≤ v 10) (room : v 10+36 ≤ 2^64) (mapped : Mapped domain 360 (v 10)) :
    if reply.length = 32 then
      ∃ u, Write text domain s v u pc writer (start+268) (hashReceipt v a 1 blocks)
        (base v+136) (reply.take width)
    else PolicyOp.Answer text domain s v pc a false := by
  have next := code.resume layout image req ready mem held
    (fun i lo _ => changes.1 i (by omega)) status len above room mapped
  simp only [decide_eq_true_eq] at next
  split <;> rename_i size
  · rw [if_pos size] at next
    obtain ⟨u,frame,link,machine,dst,source,count,hit⟩ := next
    have := req.stack.top
    have digest : SourceOp.Borrow domain a (base v+136) reply :=
      changes.borrow (by omega) (fun i lo hi => req.stack.mapped i (by omega) (by omega)) size
    have length : (reply.take width).length = width := by
      rw [List.length_take, Nat.min_eq_left (by omega)]
    refine ⟨u,frame,link,machine,dst,source,count.trans length.symm,?_,_,hit⟩
    apply (digest.take width).keep
    intro i _ hi
    exact hashReceipt.outside _ _ _ _ i (by omega)
  rw [if_neg size] at next
  exact next

end HashOp

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
