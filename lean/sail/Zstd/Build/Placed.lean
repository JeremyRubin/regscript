import Zstd.Build.Placement

/-! Placement overwrites the prefix regardless of its previous contents.
    The rare suffix and the counter array stay unchanged. -/
namespace RegScript.RV64.SailProof.ZstdOp.Build

open Zstd.BuildFse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {w : Registers} {log : Nat} {freq : List Int} {m a : RAM}

def prefixSymbols (log : Nat) (freq : List Int) :=
  store (edits log freq) (Array.replicate (positive freq).length 0)

def tableSymbols (log : Nat) (freq : List Int) := prefixSymbols log freq ++ (rare freq).toArray

theorem Outside.trans {b : RAM} (first : Outside w log m a) (last : Outside w log a b) :
    Outside w log m b := fun i stack table => (last i stack table).trans (first i stack table)

theorem Outside.frequencies (keep : Outside w log m a)
    (h : Frame domain w log freq) (data : Frequencies w m freq) : Frequencies w a freq := by
  intro i f eq
  have := (List.getElem?_eq_some_iff.mp eq).choose
  have := h.inputStack
  have := h.separate
  exact (read_same _ _ (fun j lo hi => keep j (by omega) (by omega))).trans (data i f eq)

private theorem bounded (h : Frame domain w log freq) (p : Nat × Nat)
    (mem : p ∈ edits log freq) : p.1 < (positive freq).length ∧ p.2 < 256 := by
  obtain ⟨slot,sym⟩ := List.of_mem_zip mem
  have perm := (ZstdFse.fill_eq h.valid.lo h.valid.hi h.valid.total).2
  have inside := List.mem_range.mp (perm.mem_iff.mp slot)
  obtain ⟨⟨f,i⟩,pos,hit⟩ := List.mem_flatMap.mp sym
  have idx := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp pos)).choose
  have := h.valid.cap
  have eq : p.2 = i := (List.mem_replicate.mp hit).2
  exact ⟨inside,by omega⟩

private theorem untouched (w : Registers) (writes : List (Nat × Nat)) (i : Nat)
    (away : ∀ p ∈ writes, i ≠ sym w p.1) : place w writes m i = m i := by
  induction writes generalizing m with
  | nil => rfl
  | cons p ps ih =>
    change place w ps (storeLE m 1 (sym w p.1) p.2) i = _
    have := away p List.mem_cons_self
    rw [ih (fun q mem => away q (List.mem_cons_of_mem _ mem))]
    exact store_outside _ _ _ _ _ (by omega)

private theorem writes_match (w : Registers) (writes : List (Nat × Nat))
    (small : ∀ p ∈ writes, p.2 < 256) (buf : Array Nat)
    (old : ∀ i x, buf[i]? = some x → readLE m 1 (sym w i) = x) :
    ∀ i x, (store writes buf)[i]? = some x → readLE (place w writes m) 1 (sym w i) = x := by
  induction writes generalizing buf m with
  | nil => exact old
  | cons p ps ih =>
    apply ih (fun q mem => small q (List.mem_cons_of_mem _ mem)) (buf.setIfInBounds p.1 p.2)
    intro i x read
    rw [Array.getElem?_setIfInBounds] at read
    by_cases eq : p.1 = i
    · subst i
      by_cases valid : p.1 < buf.size
      · simp [valid] at read
        rw [← read]
        exact read_store _ _ _ _ (small p List.mem_cons_self)
      simp [valid] at read
    have prev : buf[i]? = some x := by simpa [eq] using read
    refine (read_same _ _ ?_).trans (old _ _ prev)
    intro j lo hi
    apply store_outside
    unfold sym at *
    omega

private theorem prefix_matches (h : Frame domain w log freq) :
    Symbols w (place w (edits log freq) m) 0 (prefixSymbols log freq).toList ∧
      (prefixSymbols log freq).size = (positive freq).length ∧
      ∀ s ∈ prefixSymbols log freq, s ∈ positive freq := by
  let initial := Array.ofFn fun i : Fin (positive freq).length => readLE m 1 (sym w i.val)
  have old (i x : Nat) (eq : initial[i]? = some x) : readLE m 1 (sym w i) = x := by
    obtain ⟨idx,rfl⟩ := Array.getElem?_eq_some_iff.mp eq
    simp [initial]
  have same := store_independent (a := initial) (b := Array.replicate (positive freq).length 0)
    (by simp [initial]) (by simp) (ZstdFse.fill_eq h.valid.lo h.valid.hi h.valid.total).2
  refine ⟨?_,by simp [prefixSymbols,store_size],same.2⟩
  intro i x eq
  have read := writes_match w (edits log freq) (fun p mem => (bounded h p mem).2) initial old
  rw [Nat.zero_add]
  apply read
  rw [edits,same.1]
  simpa [prefixSymbols,edits] using eq

theorem Frame.placed (h : Frame domain w log freq)
    (next : Counters w m (freq.map Int.natAbs).toArray)
    (tail : Symbols w m (positive freq).length (rare freq)) :
    let b := place w (edits log freq) m
    let symbols := tableSymbols log freq
    Outside w log m b ∧ Counters w b (freq.map Int.natAbs).toArray ∧
      Symbols w b 0 symbols.toList ∧ symbols.size = 2^log ∧
      Live log (freq.map Int.natAbs).toArray symbols.toList := by
  have keep (i : Nat) (away : i < w 10 ∨ w 10 + 4 * (positive freq).length ≤ i) :
      place w (edits log freq) m i = m i := by
    apply untouched
    intro p mem
    have := (bounded h p mem).1
    unfold sym
    omega
  obtain ⟨cells,shape,active⟩ := prefix_matches (m := m) h
  have total := h.valid.total
  have top := h.stackTop
  have separate := h.tableStack
  refine ⟨fun i _ away => keep i (by omega),?_,?_,live_table h.valid.range total shape active⟩
  · intro i x eq
    have idx := (Array.getElem?_eq_some_iff.mp eq).choose
    simp only [List.size_toArray,List.length_map] at idx
    have := h.valid.cap
    refine (read_same _ _ ?_).trans (next _ _ eq)
    intro j lo hi
    unfold counters at lo hi
    apply keep
    omega
  intro i x eq
  simp only [tableSymbols,Array.toList_append,List.getElem?_append,
    Array.length_toList,shape] at eq
  split at eq
  · exact cells _ _ eq
  next ge =>
    have read := tail _ _ eq
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt ge)] at read
    rw [Nat.zero_add]
    refine (read_same _ _ ?_).trans read
    intro j lo hi
    apply keep
    unfold sym at lo
    omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Build
