import Zstd.Paged.DrainRequest

/-! Match an unsplit plain request against the linked page loop.
    On return the residual descriptor still covers its own bytes. -/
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

theorem Request.raw (h : Request domain o w m initial work lo hi (.plain tag src data) old pc)
    (hit : Link.AtPC text domain s k ZstdPC.emit w m) :
    ThroughPages domain o.visit o.arg
      (Returned domain o w m initial work lo hi (.plain tag src data) old pc) s := by
  have raw : Pending.Plain (w 2) lo hi tag src m data := h.stored
  have fits : w 13 ≤ data.size := h.fits
  have := h.area.state
  have := h.area.record
  have := h.area.input
  have := h.area.srcBuffer
  have := h.desc
  have := raw.start
  have prior := Route.priorBytes old (data.extract 0 (w 13))
  apply (literalPlainRun hit h.space.toRegion h.link h.size h.tape
    (h.hist.congr prior) h.plain (by omega)).map
  rintro back ds ⟨fuel,t,a,keep,ok,path,same,hist,trace,tail⟩
  have size : (old ++ (data.extract 0 (w 13)).data).size = old.size+w 13 := by
    rw [Array.size_append]
    have len : (data.extract 0 (w 13)).size = w 13 := by simp [Nat.min_eq_left fits]
    rw [show (data.extract 0 (w 13)).data.size = w 13 from len]
  refine ⟨fuel,t,a,keep,path,same,ok,size,?_,?_,?_⟩
  · rw [size]
    exact hist
  · rw [o.stream_congr prior,size]
    exact trace
  refine raw.tail fits ?_ ?_ ?_ ?_
  · rw [← h.desc]
    exact tail.pointer
  · have eq := tail.kind
    rw [h.desc] at eq
    exact eq
  · have eq := tail.count
    rw [h.desc,Nat.zero_add] at eq
    exact eq
  exact fun i l b => same i (by omega) (by omega) (by omega) (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Drain
