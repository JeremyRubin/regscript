import Zstd.Paged.LiteralGate
import Zstd.Paged.LiteralVisit

/-! Emit one paged Huffman fragment. Failure leaves the output
    position unchanged and may have written a partial fragment. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Emit Zstd.LiteralSource

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u : Registers} {m : RAM}
  {idx width work lo hi fuel : Nat} {tree : Zstd.Huffman} {ss : List Segment}

theorem literalCoded (old : ByteArray)
    (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+76) u m)
    (q : Queue domain m (u 9) (u 18) work lo hi tree idx width ss)
    (target : Targets domain (u 9) (u 18) work lo hi (u 11+u 10) (u 20))
    (live : 0 < u 20) (fits : u 20 ≤ remaining ss)
    (one : u 21 = 1) (limit : u 23 = 63) (bits : u 24 = 64)
    (offset : u 25 = 4096) (step : u 27 = 8) :
    ∃ k v a, Preserved u v ∧ Emit.Untouched (u 9) (u 11+u 10) (u 20) m a ∧
      match copy old (u 20) ss with
      | none => Link.AtPC Verifier.text domain s k (ZstdPC.emit+347) v a
      | some (output,rest) => Appended old output a (u 11+u 10) (u 20) ∧
          (∃ j, Queue domain a (u 9) (u 18) work lo hi tree j width rest) ∧
          Link.AtPC Verifier.text domain s k (ZstdPC.emit+206) v a := by
  have kind : ∃ tag, readLE m 4 (u 9+8) = tag ∧ 2 ≤ tag ∧ tag ≤ 3 :=
    ⟨_,rfl,by have := q.kind; omega,by have := q.kind; omega⟩
  obtain ⟨v,keep,dst,n,avail,start⟩ := Literal.codedEntry hit kind q.desc q.avail
    (Nat.lt_of_le_of_lt (quota_le ss) q.bound) (Nat.lt_of_le_of_lt fits q.bound) one
    (by have := target.fits; omega)
  have ptr := keep 9 rfl
  have frame := keep 18 rfl
  have hq : Queue domain m (v 9) (v 18) work lo hi tree idx width ss := by
    rw [ptr,frame]
    exact q
  have out : Targets domain (v 9) (v 18) work lo hi (v 10) (v 11) := by
    rw [ptr,frame,dst,n]
    exact target
  have go := Visits.traverse (site := Literal.site) Literal.visits old start hq out
    ⟨(keep 23 rfl).trans limit,(keep 24 rfl).trans bits,(keep 25 rfl).trans offset,
     (keep 27 rfl).trans step⟩ avail (show 0 < v 11 by omega) (show v 11 ≤ remaining ss by omega)
  change Traverse Literal.site domain s v m work lo hi tree width old (copy old (v 11) ss) at go
  rw [n] at go
  obtain ⟨k,w,a,same,stable,result⟩ := go
  change Emit.Untouched (v 9) (v 10) (v 11) m a at stable
  rw [ptr,dst,n] at stable
  refine ⟨k,w,a,fun i quiet => (same i quiet).trans (keep i quiet),stable,?_⟩
  cases answer : copy old (u 20) ss with
  | none =>
    rw [answer] at result
    exact result.2
  | some p =>
    obtain ⟨buf,rest⟩ := p
    rw [answer] at result
    obtain ⟨_,bytes,after,path⟩ := result
    change Appended old buf a (v 10) (v 11) at bytes
    change ∃ j, Queue domain a (v 9) (v 18) work lo hi tree j width rest at after
    rw [dst,n] at bytes
    rw [ptr,frame] at after
    exact ⟨bytes,after,path⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
