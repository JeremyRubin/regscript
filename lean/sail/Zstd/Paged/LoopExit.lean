import Zstd.Paged.LoopMemory

/-! Both early rejection PCs share the compressed-block epilogue. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Loop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


open Verifier Block

variable {domain : Nat → Prop} {o : Output} {s : Cpu} {u r b t : Registers}
  {initial base seed m a z : RAM} {work room count k pc : Nat} {p rest : Pending}
  {out made : Zstd.Bytes} {stream : Zstd.SeqStream} {recent : Zstd.Recent}
  {cmd : Zstd.Command} {state : Zstd.SeqState} {steps : List ZstdBounds.Sequence}

theorem failure (h : Space domain u work o initial pc)
    (spills : Spills u base m) (failed : IterationFailure domain u a s)
    (outside : Outside u o m a) (seed : RAM) (out : Zstd.Bytes) (n : Nat) (pages : List Delivery) :
    Result domain u work o pc seed m out n none s pages := by
  obtain ⟨_,r,fixed,path⟩ := failed
  have exit : ∃ k t, Fixed u t ∧ t 11 = 0 ∧ Link.AtPC text domain s k (ZstdPC.block+503) t a := by
    rcases path with bad | ⟨zero,go⟩
    · have tail := bad.then_tail verifier_image (by decide) (zstd_block_return.reject rv r)
      exact ⟨_,put r 11 (rv.plus 0 0),fixed.keep (Preserved.put_reg _ 11 _ rfl),rfl,tail⟩
    exact ⟨_,r,fixed,zero,go⟩
  obtain ⟨_,_,held,zero,pop⟩ := exit
  obtain ⟨b,same,value,done⟩ := zstd_block_return.finish (m := base) (a := a) verifier_image h.region.input.toStack
    h.link pop held (by rw [zero]; decide) (fun i l b => outside.spills h spills i l b)
  exact ⟨_,b,a,same,done,outside,value.trans zero⟩

theorem reject (h : Space domain u work o initial pc)
    (spills : Spills u base m) (failed : IterationFailure domain u m s)
    (seed : RAM) (out : Zstd.Bytes) (n : Nat) :
    ThroughPages domain o.visit o.arg (Result domain u work o pc seed m out n none) s :=
  .done (failure h spills failed (fun _ _ _ _ _ _ _ => rfl) seed out n [])

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Loop
