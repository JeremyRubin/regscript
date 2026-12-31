import Zstd.Paged.FastPlain

/-! The selected inline emitter reaches the same match entry for
    every literal mode. A malformed Huffman request branches away. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Fast

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open FourHNative (nativeSchedule)
open ZstdMatch (pagePieces copyPieces)

variable {domain : Nat → Prop} {o : Output} {m a z initial bytes : RAM} {s : Cpu}
  {w v u : Registers} {pos lit len dist stack fuel : Nat} {input output : Zstd.Bytes}
variable {work lo hi src tag : Nat} {p rest : Pending} {data buf : ByteArray}

theorem Start.inlineCopy (h : Start domain o w m initial work lo hi lit len dist p input)
    (run : Block.IterRuns) (hit : Link.AtPC text domain s fuel (ZstdPC.block+1214) w m) :
    Link.ThroughMemory text domain (LiteralResult domain w m work lo hi (o.address input.size)
      lit p) s := by
  cases p with
  | plain => exact h.plain hit
  | coded tree width ss =>
    obtain ⟨idx,q⟩ := h.stored
    have target : Emit.Targets domain (w 2+96) (w 18) work lo hi (o.address input.size) lit := by
      have lower : o.base ≤ o.address input.size := by unfold Output.address Output.page; omega
      have := h.span.range
      rw [← Nat.add_sub_of_le lower]
      exact h.area.targets.slice _ _ (by omega)
    obtain ⟨k,t,a,hold,same,count,go⟩ :=
      Block.iterLiterals run hit h.dispatch q target h.fits h.page h.width
    refine .done ⟨k,t,a,?_,hold 23 (by decide),?_,count,?_⟩
    · intro i ne quiet free
      simp [volatile] at quiet
      simp at free
      exact hold i (by simp; omega)
    · exact fun i _ spill desc dst => same i spill (by omega) dst
    rw [Pending.take]
    cases eq : Zstd.LiteralSource.copy .empty lit ss with
    | none =>
      rw [eq] at go
      exact go
    | some pair =>
      obtain ⟨b,r⟩ := pair
      rw [eq] at go
      exact go

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Fast
