import Zstd.Paged.LiteralCodedStep

/-! The unsplit Huffman request decides the linked return value.
    On success, the returned descriptor represents exactly the
    remaining queue and the buffer represents the logical output. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u v : Registers} {fuel pos left n pc : Nat}

open Emit Zstd.LiteralSource

variable {work lo hi idx width : Nat} {tree : Zstd.Huffman}
  {ss : List Segment} {old data : ByteArray} {answer : Option (ByteArray × List Segment)}


open Literal

variable {seed : RAM}

theorem literalCodedRun (hit : Link.AtPC text domain s fuel ZstdPC.emit w m)
    (space : CodedSpace domain w o work lo hi) (link : w 1 = address pc)
    (size : old.size+w 13 ≤ o.size) (tape : w 2 ≤ o.start)
    (hist : o.History m seed (logical old) old.size)
    (q : Queue domain m (w 12) (w 10) work lo hi tree idx width ss)
    (fits : w 13 ≤ remaining ss) :
    ThroughPages domain o.visit o.arg (fun back pages =>
      ∃ k v a, Preserved w v ∧ Link.AtPC text domain back k pc v a ∧ Literal.Outside w o m a ∧
        match copy old (w 13) ss with
        | none => v 10 = 0
        | some (data,rest) => v 10 = 1 ∧ data.size = old.size+w 13 ∧
            o.History a seed (logical data) data.size ∧
            o.stream (logical old) old.size ++ pages = o.stream (logical data) data.size ∧
            ∃ j, Queue domain a (w 12) (w 10) work lo hi tree j width rest) s := by
  have state : Coded domain w work lo hi tree width (copy old (w 13) ss)
      old.size (w 13) (Emit.saved w m) (logical old) :=
    ⟨idx,ss,old,space.save q,fits,rfl,rfl,rfl⟩
  apply (literalHistory hit space.toRegion link size tape hist (coded space) state).map
  rintro back pages ⟨k,v,a,keep,path,kept,next⟩
  refine ⟨k,v,a,keep,path,kept,?_⟩
  rcases next with ⟨ok,bytes,out,trace,j,tail,data,after,_,model,len,same⟩ | ⟨bad,no⟩
  · obtain ⟨rest,endModel,finalQueue⟩ := after.zero data
    rw [← model,endModel]
    subst bytes
    exact ⟨ok,len,by rw [len]; exact out,by rw [len]; exact trace,j,finalQueue⟩
  rw [no]
  exact bad

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
