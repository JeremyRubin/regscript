import Zstd.Paged.MatchDispatch
import Zstd.Paged.MatchFragment
import Zstd.Paged.MatchPiece

/-! A passing source check implies a disjoint seed even when the
    two physical addresses run in reverse logical order. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Verifier ZstdMatch

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}

variable {n : Nat}

theorem Span.ofOwner (h : o.Layout domain) (atPos : o.At m pos) (live : pos < o.size)
    (owner : installedOwner o m pos dist = (pos-dist)/2048)
    (prior : dist ≤ pos) (positive : 0 < dist) (window : dist ≤ 16384) (length : 0 < len) :
    Span domain (o.address pos) (o.address (pos-dist)) dist (pieceLength pos dist len) := by
  obtain ⟨nonzero,_,d,s⟩ := piece_bounds (p := pos) (d := dist) length
  have := h.bufferTop
  have := o.slot_lt (pos/2048)
  have := o.slot_lt ((pos-dist)/2048)
  have apart := seed_disjoint o.slot (fun j => readLE (o.install m pos) 2 (o.ptr+24+2*j))
    prior length owner (atPos.install h live).2
  dsimp only at apart
  unfold Output.address Output.page
  refine ⟨by omega,by omega,?_,?_,positive,nonzero,by omega,window,by omega⟩
  all_goals exact fun j l b => h.buffer j (by omega) (by omega)

theorem Prepared.done (prep : Prepared w t o pos dist len)
    (same : ∀ j, j ∉ [8,10,12,20,21] → r j = t j)
    (count : r 8 = n) (keep : Held r u) :
    Active w u o dist len ∧ u 8 = n ∧ u 19 = 1 := by
  have old (i : Nat) (ne : i ≠ 1) (quiet : volatile i = false)
      (free : i ∉ [8,20,21,22,25]) : u i = t i := by
    rw [keep i ne quiet (by simp at free; simp; omega)]
    exact same i (by simp [volatile] at quiet; simp at free; simp; omega)
  refine ⟨⟨⟨(old 2 (by decide) rfl (by decide)).trans prep.stack,?_⟩,
    (old 9 (by decide) rfl (by decide)).trans prep.distance,
    (old 18 (by decide) rfl (by decide)).trans prep.output,
    (old 23 (by decide) rfl (by decide)).trans prep.threshold,
    (old 24 (by decide) rfl (by decide)).trans prep.short,
    (old 26 (by decide) rfl (by decide)).trans prep.remaining,
    (old 27 (by decide) rfl (by decide)).trans prep.page⟩,
    (keep 8 (by decide) rfl (by decide)).trans count,
    (old 19 (by decide) rfl (by decide)).trans prep.success⟩
  intro i q ne free
  refine Eq.trans ?_ (prep.other i q ne free)
  simp [slots] at free
  exact old i (by omega) q (by simp; omega)

theorem copyFragment (hit : Link.AtPC text domain s fuel (ZstdPC.copy+103) t (preparedRAM o m pos dist))
    (h : o.Layout domain) (st : o.Stored m) (atPos : o.At m pos)
    (prep : Prepared w t o pos dist len)
    (ok : installedOwner o m pos dist = (pos-dist)/2048)
    (prior : dist ≤ pos) (positive : 0 < dist) (window : dist ≤ 16384)
    (length : 0 < len) (size : pos+len ≤ o.size) :
    let n := pieceLength pos dist len
    Link.ThroughMemory text domain (fun back => ∃ r, Active w r o dist len ∧ r 8 = n ∧
      r 19 = 1 ∧ Resume domain back (ZstdPC.copy+194) r (copied o m pos dist n)) s := by
  have := h.limit
  have live : pos < o.size := by omega
  obtain ⟨_,r,count,target,src,same,go⟩ :=
    piece hit h ((st.install h pos).note h live dist) prep (by omega)
  have span := Span.ofOwner h atPos live ok prior positive window length
  apply (span.copy count ((same 9 (by decide)).trans prep.distance)
    ((same 24 (by decide)).trans prep.short) target src go).map
  rintro back ⟨u,keep,next⟩
  obtain ⟨regs,n,yes⟩ := prep.done same count keep
  exact ⟨u,regs,n,yes,next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
