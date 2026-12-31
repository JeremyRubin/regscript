import Zstd.Build.ScatterRepeat

/-! The outer placement loop follows signed frequencies in input order.
    Each positive slot is written once. A single walk budget covers all
    masked additions, including skips over the reserved suffix. -/
namespace RegScript.RV64.SailProof.ZstdOp.Build

open Verifier Zstd.BuildFse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {domain : Nat → Prop} {w t : Registers} {log high symbol fuel : Nat}
  {s : Cpu} {m : RAM} {freq : List Int} {cap : Nat} {slots : List Nat}

private theorem positive_cons (f : Int) (fs : List Int) (symbol : Nat) :
    positive (f :: fs) symbol = List.replicate f.toNat symbol ++ positive fs (symbol+1) := by
  simp [positive, List.zipIdx_cons]

private theorem ScatterState.symbols (reg : ScatterState w t log high symbol)
    (h : Frame domain w log freq) (limit : high ≤ 2^log)
    (hit : Link.AtPC text domain s fuel (ZstdPC.buildFse+39) t m) (data : Frequencies w m freq)
    (fs : List Int) (live : 0 < fs.length) (len : symbol+fs.length = freq.length)
    (read : ∀ i, fs[i]? = freq[symbol + i]?)
    (order : ScatterOrder log high (t 17) (positive fs symbol).length cap slots) :
    ∃ k u, k ≤ 8*fs.length + 5*(positive fs symbol).length + 3*cap ∧
      Link.AtPC text domain s (fuel+k) (ZstdPC.buildFse+53) u
        (place w (slots.zip (positive fs symbol)) m) ∧ Fixed w u log := by
  induction fs generalizing symbol t m fuel cap slots with
  | nil => simp at live
  | cons f fs ih =>
    have idx : freq[symbol]? = some f := by simpa using (read 0).symm
    have bound := (h.valid.range f (List.mem_of_getElem? idx)).2
    have := h.limit
    have := h.valid.cap
    have inside : symbol < freq.length := by omega
    have count : f.toNat ≤ 512 := by omega
    rw [positive_cons, List.length_append, List.length_replicate] at order
    obtain ⟨r, loaded, pos, word, check⟩ := reg.load hit h data idx
    rw [← pos] at order
    obtain ⟨k,u,a,rem,rest,cost,done,data',state,tail,mem⟩ :=
      loaded.copies h data (by omega) limit count word check
        (tail := positive fs (symbol+1)) order
    obtain ⟨next,step⟩ := state.next done h inside
    rw [positive_cons, List.length_append, List.length_replicate, List.length_cons, ← mem]
    rw [List.length_cons] at len
    by_cases endList : fs = []
    · subst fs
      rw [List.length_nil] at len
      rw [if_pos (by omega)] at step
      have final : place w (rest.zip (positive [] (symbol+1))) a = a := by
        simp [place, positive]
      rw [final]
      refine ⟨4+k+2,_,by omega,?_,next.toFixed⟩
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      exact step
    have remain : 0 < fs.length :=
      Nat.pos_of_ne_zero (fun eq => endList (List.length_eq_zero_iff.mp eq))
    rw [if_neg (by omega)] at step
    have suffix (i : Nat) : fs[i]? = freq[symbol+1 + i]? := by
      have eq := read (i+1)
      rw [List.getElem?_cons_succ, show symbol+(i+1) = symbol+1 + i by omega] at eq
      exact eq
    obtain ⟨j,v,total,exit,fixed⟩ :=
      ih next step data' remain (by omega) suffix (cap := rem) (slots := rest) tail
    refine ⟨4+k+2+j,v,by omega,?_,fixed⟩
    rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    exact exit

private theorem initialOrder (h : Frame domain w log freq) :
    ScatterOrder log (positive freq).length 0 (positive freq).length (2^log)
      (ZstdFse.spread log (positive freq).length) := by
  intro live
  have order := (ZstdFse.fill_eq h.valid.lo h.valid.hi h.valid.total).1
  have := h.valid.total
  rw [ZstdFse.fill, if_neg live, show ZstdFse.size log - (rare freq).length =
    (positive freq).length by unfold ZstdFse.size; omega] at order
  exact ⟨Nat.pos_of_ne_zero live,order⟩

theorem scatterBound (h : Frame domain w log freq) (data : Frequencies w m freq)
    (fixed : Fixed w t log) (high : t 15 = (positive freq).length)
    (hit : Link.AtPC text domain s fuel (ZstdPC.buildFse+29) t m) :
    ∃ k u, k ≤ 8 + 8*freq.length + 5*(positive freq).length + 3*2^log ∧
      Link.AtPC text domain s (fuel+k) (ZstdPC.buildFse+53) u (place w (edits log freq) m) ∧
      Fixed w u log := by
  have := h.valid.total
  obtain ⟨start, pos⟩ := ScatterState.initial h fixed high
  have setup := hit.then_tail verifier_image (by decide) (zstd_build_scatter.setup rv t)
  have order := initialOrder h
  have plan : ScatterOrder log (positive freq).length (scatterRegs rv t 17)
      (positive freq).length (2^log) (ZstdFse.spread log (positive freq).length) := by
    rw [pos]; exact order
  obtain ⟨k,u,cost,done,post⟩ := start.symbols h (by omega) setup data freq h.nonempty
    (by omega) (fun i => by rw [Nat.zero_add]) plan
  refine ⟨8+k,u,by omega,?_,post⟩
  rw [← Nat.add_assoc]
  exact done

theorem scatter (h : Frame domain w log freq) (data : Frequencies w m freq)
    (fixed : Fixed w t log) (high : t 15 = (positive freq).length)
    (hit : Link.AtPC text domain s fuel (ZstdPC.buildFse+29) t m) :
    ∃ k u, Link.AtPC text domain s (fuel+k) (ZstdPC.buildFse+53) u (place w (edits log freq) m) ∧
      Fixed w u log := by
  obtain ⟨k,u,_,done⟩ := scatterBound h data fixed high hit
  exact ⟨k,u,done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Build
