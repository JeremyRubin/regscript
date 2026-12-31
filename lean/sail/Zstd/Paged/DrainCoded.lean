import Zstd.Paged.DrainRequest
import Zstd.Paged.PendingSplit

/-! The request's own logical buffer starts at zero. Prefixing the
    prior output does not change either Huffman cursor or status. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Drain

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open Zstd.LiteralSource

variable {domain : Nat → Prop} {sp frame work lo hi n tag src : Nat}
  {m a : RAM} {data buf : ByteArray} {p rest : Pending}
variable {o : Output} {s : Cpu} {w t v : Registers} {k pc pos len dist : Nat}
  {initial z : RAM} {old made : Zstd.Bytes}

theorem Request.coded {tree : Zstd.Huffman} {width : Nat} {ss : List Segment}
    (h : Request domain o w m initial work lo hi (.coded tree width ss) old pc)
    (hit : Link.AtPC text domain s k ZstdPC.emit w m) :
    ThroughPages domain o.visit o.arg
      (Returned domain o w m initial work lo hi (.coded tree width ss) old pc) s := by
  obtain ⟨idx,q⟩ := h.stored
  have q' : Emit.Queue domain m (w 12) (w 10) work lo hi tree idx width ss := by
    rw [h.desc]
    exact q
  apply (literalCodedRun (old := ⟨old⟩) hit h.space h.link h.size h.tape h.hist q' h.fits).map
  rintro back ds ⟨fuel,t,a,keep,path,same,res⟩
  refine ⟨fuel,t,a,keep,path,same,?_⟩
  rw [Zstd.Sequence.copy_from_empty] at res
  rw [Pending.take]
  cases eq : copy .empty (w 13) ss with
  | none =>
    rw [eq] at res
    exact res
  | some pair =>
    obtain ⟨b,r⟩ := pair
    rw [eq,h.desc] at res
    obtain ⟨ok,size,hist,trace,tail⟩ := res
    have append : (ByteArray.mk old ++ b) = ByteArray.mk (old ++ b.data) := by
      apply ByteArray.ext
      rw [ByteArray.data_append]
    rw [append] at size hist trace
    exact ⟨ok,size,hist,trace,tail⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Drain
