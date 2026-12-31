import Zstd.Paged.ReplayWire
import Zstd.Paged.MatchCall

/-! The linked match call implements the wire operation from the
    caller's own RAM. Even the guard failure and zero length paths
    restore the stack and preserve unrelated memory. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

open ZstdMatch (pieceLength pagePieces copyPieces)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000


open Verifier

variable {domain : Nat → Prop} {o : Output} {w : Registers} {m initial : RAM}
  {input : Zstd.Bytes} {pc fuel : Nat} {s : Cpu}

theorem Region.executeWire (h : Region domain w o)
    (hist : o.History m initial (Zstd.memory input) input.size)
    (size : input.size+w 12 ≤ o.size) (bound : w 12 ≤ 16384) :
    let result := execute o (saved w m) input.size (w 11) (w 12)
    Corresponds o m initial input (w 11) (w 12) result.1 result.2.1 result.2.2 := by
  dsimp only [execute]
  split
  · rename_i good
    have := h.record
    have := h.tape
    have := h.buffer
    have start : o.History (saved w m) initial (Zstd.memory input) input.size := by
      apply hist.same
      all_goals exact fun i l _ => saved.outside h.frame m i (.inr (by omega))
    have ok : Zstd.guarded (some o.slot) input (w 11) (w 12) :=
      ⟨good.1,good.2.2,fun _ => ⟨good.2.1,bound⟩⟩
    have path := run.wire h.layout start h.visit ok size
    dsimp only [Corresponds] at path ⊢
    split at path
    · exact path
    obtain ⟨status,total,final,stream,table⟩ := path
    refine ⟨status,total,final,stream,?_⟩
    intro enabled src page
    have keep : readLE (saved w m) 2 (o.last+2*src) = readLE m 2 (o.last+2*src) :=
      read_same _ _ fun i l _ => saved.outside h.frame m i (.inr (by have := h.last enabled; omega))
    rw [table enabled src page,keep]
  rename_i bad
  have denied : ¬Zstd.guarded (some o.slot) input (w 11) (w 12) :=
    fun ok => bad ⟨ok.1,(ok.2.2 rfl).1,ok.2.1⟩
  rw [Corresponds,Zstd.wire_failed _ _ _ _ (.inl denied)]

theorem callWire (hit : Link.AtPC text domain s fuel ZstdPC.copy w m)
    (h : Region domain w o) (link : w 1 = address pc)
    (hist : o.History m initial (Zstd.memory input) input.size)
    (size : input.size+w 12 ≤ o.size) (bound : w 12 ≤ 16384) :
    ThroughPages domain o.visit o.arg (fun back events =>
      ∃ k r a, Preserved w r ∧ Outside w o m a ∧
        Corresponds o m initial input (w 11) (w 12) (r 10) a events ∧
        Link.AtPC text domain back k pc r a) s := by
  apply (call hit h link hist.stored hist.atPos size).map
  rintro back events ⟨eq,away,k,r,keep,status,exit⟩
  refine ⟨k,r,_,keep,away,?_,exit⟩
  rw [eq,status]
  exact h.executeWire hist size bound

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
