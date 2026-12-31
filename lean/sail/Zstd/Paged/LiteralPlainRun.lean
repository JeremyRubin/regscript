import Zstd.Paged.LiteralPlainStep

/-! A raw or repeated request always returns success under its span
    conditions, even when it crosses more pages than the cache holds. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u v : Registers} {fuel pos left n pc : Nat}

variable {tag unused src start : Nat} {bytes seed : RAM}


open Literal

private theorem Literal.Plain.save (plain : Plain domain w o tag unused pos left src m bytes)
    (space : Region domain w o) (above : w 2 ≤ src) :
    Plain domain w o tag unused pos left src (Emit.saved w m) bytes := by
  have := space.desc
  refine { plain with pointer := ?_, kind := ?_, count := ?_, data := ?_ }
  · exact (read_same _ _ fun i l _ => space.stack.keep m i (by omega)).trans plain.pointer
  · exact (read_same _ _ fun i l _ => space.stack.keep m i (by omega)).trans plain.kind
  · exact (read_same _ _ fun i l _ => space.stack.keep m i (by omega)).trans plain.count
  exact fun i h => (space.stack.keep _ _ (by omega)).trans (plain.data i h)

theorem literalPlainRun (hit : Link.AtPC text domain s fuel ZstdPC.emit w m)
    (space : Region domain w o) (link : w 1 = address pc) (size : pos+w 13 ≤ o.size)
    (tape : w 2 ≤ o.start) (hist : o.History m seed bytes pos)
    (plain : Plain domain w o tag unused pos (w 13) src m bytes) (above : w 2 ≤ src) :
    ThroughPages domain o.visit o.arg (fun back pages =>
      ∃ k v a, Preserved w v ∧ v 10 = 1 ∧ Link.AtPC text domain back k pc v a ∧
        Literal.Outside w o m a ∧
        o.History a seed bytes (pos+w 13) ∧
        o.stream bytes pos ++ pages = o.stream bytes (pos+w 13) ∧
        Plain domain w o tag unused (pos+w 13) 0 (src + sourceStep tag (w 13)) a bytes) s := by
  have state : Uncoded domain w o tag unused pos src bytes pos (w 13) (Emit.saved w m) bytes := by
    refine ⟨Nat.le_refl _,rfl,?_⟩
    simpa [sourceStep] using plain.save space above
  apply (literalHistory hit space link size tape hist (uncoded space) state).map
  rintro back pages ⟨k,v,a,keep,path,kept,next⟩
  rcases next with ⟨ok,actual,out,trace,_,same,rest⟩ | ⟨_,bad⟩
  · subst actual
    rw [Nat.add_sub_cancel_left] at rest
    exact ⟨k,v,a,keep,ok,path,kept,out,trace,rest⟩
  exact False.elim bad

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
