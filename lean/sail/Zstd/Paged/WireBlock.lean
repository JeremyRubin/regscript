import Zstd.Paged.WireRender

/-! Lift the sequence comparison through table selection, including
    table reuse, count zero and malformed headers. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Zstd (Bytes Tables States Recent SeqState seqLoop seqStep seqOps bitRead wireCopy)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {o : Output} {input tail data : ByteArray} {p : Pending} {out lit : Bytes}
  {tables : Tables} {states : States} {recent : Recent} {prior : SeqState}
  {count left room used : Nat}

theorem headerBounds {s : Zstd.SeqStream} {n bound : Nat} (valid : prior.Valid)
    (ok : Zstd.seqHeader seqOps bitRead input n bound prior = some (some s)) :
    s.tables.Valid ∧ s.states.InRange s.tables ∧ 0 < s.count ∧
      s.count ≤ (bound-n)/3 ∧ n ≤ bound := by
  obtain ⟨tables,states⟩ := Zstd.Sequence.header_valid valid (s := s) (input := input)
    (litCount := n) (limit := bound) (by rwa [Zstd.wordRead_eq])
  refine ⟨tables,states,?_⟩
  simp [Zstd.seqHeader,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨fit,head,_,tail⟩ := ok
  split at tail
  · simp [Option.bind_eq_some_iff] at tail
  simp [Option.bind_eq_some_iff] at tail
  obtain ⟨count,_,_,bounded,rest⟩ := tail
  grind

theorem headerEmpty {n bound : Nat}
    (ok : Zstd.seqHeader seqOps bitRead input n bound prior = some none) :
    0 < n ∧ n ≤ bound := by
  simp [Zstd.seqHeader,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨fit,head,_,tail⟩ := ok
  split at tail
  · simp [Option.bind_eq_some_iff] at tail
    exact ⟨Nat.pos_of_ne_zero tail.2,fit⟩
  simp [Option.bind_eq_some_iff] at tail

theorem cursorBlock_reject (valid : prior.Valid) (bad : p.drain = none) :
    cursorBlock o tail p out prior = none := by
  rw [cursorBlock]
  cases hdr : Zstd.seqHeader seqOps bitRead tail p.count (Decode.limit o.size out.size) prior with
  | none => rfl
  | some h =>
    cases h with
    | none => rw [bad]; rfl
    | some s =>
      obtain ⟨tables,indices,_⟩ := headerBounds valid hdr
      exact cursorLoop_reject tables indices bad

theorem cursorBlock_eq (valid : prior.Valid) (plan : p.Valid) :
    cursorBlock o tail p out prior = (do
      let lit ← p.drain
      let bound := Decode.limit o.size out.size
      let (steps,state) ← Zstd.wireReadSequences bitRead tail lit.size bound prior
      guard (ZstdBounds.block 16384 out.size bound ⟨lit.size,steps.length,steps⟩).complete
      let made ← Zstd.render wireCopy (some o.slot) lit.data out 0 steps
      return (made,state,steps)) := by
  cases full : p.drain with
  | none => exact cursorBlock_reject valid full
  | some lit =>
    have len := plan.size full
    simp only [cursorBlock,← Zstd.readSequences_eq,Zstd.readSequences,Zstd.readSequencesWith,
      bind,Option.bind_some,len]
    cases hdr : Zstd.seqHeader seqOps bitRead tail p.count (Decode.limit o.size out.size) prior with
    | none => rfl
    | some h =>
      cases h with
      | none =>
        have := headerEmpty hdr
        have whole : lit.data.extract 0 lit.size = lit.data := by
          rw [← ByteArray.size_data (a := lit)]
          simp
        simp [ZstdBounds.block,ZstdBounds.sequences,Zstd.render,full,whole,guard,
          show ¬ (Decode.limit o.size out.size < p.count ∨ p.count = 0) by omega]
      | some s =>
        obtain ⟨tables,indices,live,few,fits⟩ := headerBounds valid hdr
        simp only [Option.bind_some]
        rw [cursorLoop_eq tables indices plan live few fits,full]
        simp only [bind,Option.bind_some,len]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
