import Zstd.Paged.MatchOutput

/-! One arrival replaces the prior slot owner before source validation.
    Last-use writes, when enabled, are indexed by the source page. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}

theorem Output.Stored.same (st : o.Stored m)
    (record : ∀ i, o.ptr ≤ i → i < o.ptr+184 → (i < o.ptr+8 ∨ o.ptr+12 ≤ i) →
      (i < o.ptr+24 ∨ o.ptr+160 ≤ i) → a i = m i)
    (tape : ∀ i, o.start ≤ i → i < o.start+o.tape.size → a i = m i) : o.Stored a := by
  refine ⟨(read_same _ _ ?_).trans st.base,(read_same _ _ ?_).trans st.size,
    (read_same _ _ ?_).trans st.start,(read_same _ _ ?_).trans st.visit,
    (read_same _ _ ?_).trans st.arg,(read_same _ _ ?_).trans st.last,?_⟩
  all_goals first
    | exact fun i l h => record i (by omega) (by omega) (by omega) (by omega)
    | exact fun i h => by rw [tape _ (by omega) (by omega),st.bytes i h]

theorem Output.install_outside (o : Output) (m : RAM) (pos i : Nat)
    (away : i < o.ptr+24 ∨ o.ptr+160 ≤ i) : o.install m pos i = m i := by
  have := o.slot_lt (pos/2048)
  unfold install
  split
  · rw [owner,store_outside _ _ _ _ _ (by omega),store_outside _ _ _ _ _ (by omega)]
  rfl

theorem Output.Stored.install (st : o.Stored m) (h : o.Layout domain) (pos : Nat) :
    o.Stored (o.install m pos) := by
  have := h.recordTape
  exact st.same (fun i _ _ _ away => o.install_outside _ _ i away)
    (fun i l r => o.install_outside _ _ i (by omega))

theorem Output.At.install (atPos : o.At m pos) (h : o.Layout domain) (live : pos < o.size) :
    readLE (o.install m pos) 8 (o.ptr+152) = o.page (pos/2048) ∧
    readLE (o.install m pos) 2 (o.owner (pos/2048)) = pos/2048 := by
  have := h.limit
  have := h.bufferTop
  have := o.slot_lt (pos/2048)
  unfold Output.install
  split
  · refine ⟨read_store _ _ _ _ (by unfold page; omega),?_⟩
    refine (read_same _ _ ?_).trans (read_store m _ _ _ (by omega))
    intro i l b
    unfold owner at l b
    exact store_outside _ _ _ _ _ (by omega)
  rename_i mid
  exact ⟨atPos.current mid,atPos.owned mid⟩

theorem Output.note_outside (o : Output) (m : RAM) (pos dist i : Nat) (live : pos < o.size)
    (away : o.last ≠ 0 → i < o.last ∨ o.last+o.lastBytes ≤ i) : o.note m pos dist i = m i := by
  unfold note
  split
  · rfl
  rename_i last
  have sep := away last
  unfold lastBytes at sep
  exact store_outside _ _ _ _ _ (by omega)

theorem Output.Stored.note (st : o.Stored m) (h : o.Layout domain) (live : pos < o.size)
    (dist : Nat) : o.Stored (o.note m pos dist) := by
  apply st.same
  · exact fun i l r _ _ => o.note_outside _ _ _ i live
      (fun nz => by have := h.recordLast nz; omega)
  exact fun i l r => o.note_outside _ _ _ i live (fun nz => by have := h.tapeLast nz; omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
