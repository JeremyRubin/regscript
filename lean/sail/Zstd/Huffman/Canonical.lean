import VerifierFetch
import Zstd.Huffman.CanonicalRanks
import Zstd.Huffman.CanonicalWrite
import Zstd.Huffman.CanonicalRankVerifier
import Zstd.Huffman.CanonicalSymbolVerifier
import Zstd.Huffman.CanonicalWriteVerifier

/-! From the checked weight histogram at +597 to the new Huffman
    table at +213. Each symbol occupies its canonical rank interval.
    The symbol index increases within each rank and the code width
    decreases as the rank increases. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 550000

namespace Canonical

variable {domain : Nat → Prop} {v r : Registers} {m a : RAM}
  {ws done rest : List Nat} {log w fuel start : Nat} {text : List Nat} {s : Cpu}

theorem SymbolCode.step (code : SymbolCode (loadLinked text 0) start)
    (write : WriteCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+621) r a)
    (h : Input domain v m ws log) (part : ws = done ++ w::rest)
    (reg : Symbol v r ws log done.length) (mem : Progress v m a ws done log) :
    ∃ k u b, Symbol v u ws log done.length ∧ Progress v m b ws (done++[w]) log ∧
      Link.AtPC text domain s k (start+619) u b := by
  obtain ⟨t,selected,weight,go⟩ := code.fetch image hit h part reg mem
  by_cases unused : w = 0
  · rw [if_pos unused] at go
    rw [unused]
    exact ⟨_,t,a,selected,mem.skip,go⟩
  rw [if_neg unused] at go
  have pos := Nat.pos_of_ne_zero unused
  obtain ⟨_,emitter,ready⟩ := code.beginWrite image go h part pos selected mem weight
  obtain ⟨k,u,finish,tail⟩ := write.run image h part pos emitter ready
  have bound := (h.address (h.present part)).1
  have := h.cap
  have := h.room part pos
  have value : rv.low (u 29) = cursor ws done w+2^(w-1) := by
    rw [finish.current]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨k+2,u,_,finish.toSymbol,mem.add h part pos,?_⟩
  unfold writtenRAM
  apply tail.then_segment image (by decide)
  rw [code.save,finish.slot,show rv.plus (Histogram.slot v w) 0 = Histogram.slot v w from
    Nat.mod_eq_of_lt bound]
  exact Link.Reaches.store value (Link.Reaches.tail _ _ _ _)

theorem SymbolCode.loop (code : SymbolCode (loadLinked text 0) start)
    (write : WriteCode (loadLinked text 0) start) (image : Link.Image text)
    (h : Input domain v m ws log) (part : ws = done ++ rest)
    (reg : Symbol v r ws log done.length) (mem : Progress v m a ws done log)
    (hit : Link.AtPC text domain s fuel (if rest.length = 0 then start+213 else start+621) r a) :
    ∃ k u b, Symbol v u ws log ws.length ∧ Progress v m b ws ws log ∧
      Link.AtPC text domain s k (start+213) u b := by
  induction rest generalizing done r a fuel with
  | nil =>
    rw [List.append_nil] at part
    subst done
    exact ⟨_,_,_,reg,mem,hit⟩
  | cons w rest ih =>
    rw [List.length_cons,if_neg (by omega)] at hit
    obtain ⟨k,u,b,same,progress,go⟩ := code.step write image hit h part reg mem
    have size : ws.length = done.length+1+rest.length := by simp [part]; omega
    have := h.small
    let t := put u 15 (rv.plus (u 15) 1)
    have idx : t 15 = done.length+1 := by
      change rv.plus (u 15) 1 = _
      rw [same.index]
      exact Nat.mod_eq_of_lt (by omega)
    have next : Symbol v t ws log (done++[w]).length := by
      refine ⟨?_,same.count,same.table,same.depth,by simpa using idx,same.weights,same.one⟩
      intro j free
      have keep := same.keep j free
      simp at free
      simp only [t,put,free,↓reduceIte,keep]
    apply ih (r := t) (fuel := k+2) (done := done++[w]) (a := b)
      (by rw [part,List.append_assoc]; rfl) next progress
    have step := code.next rv u
    dsimp only at step
    rw [show put u 15 (rv.plus (u 15) 1) 15 = done.length+1 from idx,same.count] at step
    by_cases last : rest.length = 0
    · rw [if_pos last]
      rw [if_pos (by omega)] at step
      exact go.then_tail image (by decide) step
    rw [if_neg last]
    rw [if_neg (by omega)] at step
    exact go.then_tail image (by decide) step

end Canonical

theorem zstdCanonical {domain : Nat → Prop} {v : Registers} {m : RAM} {ws : List Nat}
    {log fuel : Nat} {s : Cpu} (hit : Link.AtPC text domain s fuel (ZstdPC.block+597) v m)
    (h : Canonical.Input domain v m ws log) :
    ∃ k u b, Canonical.Symbol v u ws log ws.length ∧ Canonical.Progress v m b ws ws log ∧
      Link.AtPC text domain s k (ZstdPC.block+213) u b := by
  obtain ⟨k,r,a,reg,mem,go⟩ := zstd_huffman_canonical_rank.run verifier_image hit h
  apply zstd_huffman_canonical_symbol.loop (fuel := k) (s := s) (done := []) (rest := ws)
    zstd_huffman_canonical_write verifier_image h
    (List.nil_append ws).symm reg mem
  have := h.length
  rw [if_neg (by omega)]
  exact go

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
