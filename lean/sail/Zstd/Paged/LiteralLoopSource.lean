import Zstd.Paged.LiteralLoopRegion
import Zstd.Paged.LiteralPlain
import Zstd.Paged.LiteralCoded

/-! A fragment chooses its source at the descriptor tag. The raw
    and repeated paths are total under their span conditions. Only
    Huffman decoding can reject within the fragment. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u v : Registers} {fuel pos left n pc : Nat}


open Emit Zstd.LiteralSource

/-- Both postconditions refer to memory before position advance. -/
inductive Source (domain : Nat → Prop) (u : Registers) (a : RAM)
    (next failed : RAM → Prop) : Prop where
  | plain {src total tag : Nat} (h : PlainInput domain u a src total tag)
      (step : next (plainRAM u a src total tag))
  | coded {work lo hi idx width : Nat} {tree : Zstd.Huffman} {ss : List Segment}
      (old : ByteArray) (q : Queue domain a (u 9) (u 18) work lo hi tree idx width ss)
      (target : Targets domain (u 9) (u 18) work lo hi (u 11+u 10) (u 20))
      (fits : u 20 ≤ remaining ss)
      (step : ∀ z, Emit.Untouched (u 9) (u 11+u 10) (u 20) a z →
        match copy old (u 20) ss with
        | none => failed z
        | some (output,rest) => Appended old output z (u 11+u 10) (u 20) →
            (∃ j, Queue domain z (u 9) (u 18) work lo hi tree j width rest) → next z)

variable {next failed : RAM → Prop}

def WrittenAt (domain : Nat → Prop) (o : Output) (w u : Registers) (a : RAM)
    (pos n : Nat) (next failed : RAM → Prop) (s : Cpu) :=
  ∃ k v z, Restores u v ∧ Written w o a z pos n ∧
    (next z ∧ Link.AtPC text domain s k (ZstdPC.emit+206) v z ∨
     failed z ∧ Link.AtPC text domain s k (ZstdPC.emit+347) v z)

theorem Source.run (src : Source domain u (o.install a pos) next failed)
    (hit : Link.AtPC text domain s fuel (ZstdPC.emit+76) u (o.install a pos))
    (r : Regs w u left) (dst : u 11+u 10 = o.address pos) (count : u 20 = n)
    (live : 0 < n) :
    Link.ThroughMemory text domain (WrittenAt domain o w u a pos n next failed) s := by
  cases src with
  | @plain source total tag h step =>
    apply (literalPlain hit h).map
    rintro back ⟨k,v,keep,path⟩
    refine ⟨k,v,_,keep,?_,.inl ⟨step,path⟩⟩
    intro i desc out
    rw [← r.desc] at desc
    rw [← dst,← count] at out
    exact plainRAM.outside _ _ _ _ _ i (by omega) (by omega) out
  | @coded work lo hi idx width tree ss old q target fits step =>
    obtain ⟨k,v,z,same,away,path⟩ := literalCoded old hit q target
      (by omega) fits r.one r.limit r.bits r.offset r.step
    have written : Written w o a z pos n := by
      intro i desc out
      rw [← r.desc] at desc
      rw [← dst,← count] at out
      exact away i (by omega) out
    refine .done ⟨k,v,z,fun i _ quiet => same i quiet,written,?_⟩
    have result := step z away
    cases answer : copy old (u 20) ss with
    | none =>
      rw [answer] at path result
      exact .inr ⟨result,path⟩
    | some pair =>
      obtain ⟨buf,rest⟩ := pair
      rw [answer] at path result
      obtain ⟨bytes,queue,endPC⟩ := path
      exact .inl ⟨result bytes queue,endPC⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
