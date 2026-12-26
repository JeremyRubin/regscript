import Zstd.Paged.Wire

/-! A completed sequence block keeps the old tables or retains the
    three validated tables selected by its own header. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Header

open Zstd (Bytes SeqState)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {o : Output} {input : ByteArray} {p : Pending} {out made : Bytes}
  {state prior : SeqState} {steps : List ZstdBounds.Sequence}

private theorem loopValid {tables : Zstd.Tables} {states : Zstd.States}
    {left room count : Nat} {recent : Zstd.Recent}
    (valid : tables.Valid) (run : cursorLoop o input tables states left p out room recent count =
      some (made,state,steps)) : state.Valid := by
  induction count generalizing states left p out room recent steps with
  | zero =>
    simp [cursorLoop,guard,Option.bind_eq_some_iff] at run
    obtain ⟨_,_,_,_,rfl,_⟩ := run
    exact fun t eq => (Option.some.inj eq) ▸ valid
  | succ k ih =>
    simp only [cursorLoop,bind,pure,Option.bind_eq_some_iff] at run
    obtain ⟨_,_,⟨_,_⟩,_,_,_,⟨_,_,_⟩,more,last⟩ := run
    simp only [Option.some.injEq,Prod.mk.injEq] at last
    obtain ⟨rfl,rfl,rfl⟩ := last
    exact ih more

theorem blockValid (valid : prior.Valid)
    (run : cursorBlock o input p out prior = some (made,state,steps)) : state.Valid := by
  simp only [cursorBlock,bind] at run
  cases hdr : Zstd.seqHeader Zstd.seqOps Zstd.bitRead input p.count
      (Decode.limit o.size out.size) prior with
  | none => rw [hdr,Option.bind_none] at run; contradiction
  | some selection =>
    rw [hdr,Option.bind_some] at run
    cases selection with
    | none =>
      simp [Option.bind_eq_some_iff] at run
      obtain ⟨_,_,_,rfl,_⟩ := run
      exact valid
    | some stream => exact loopValid (headerBounds valid hdr).1 run
end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Header
