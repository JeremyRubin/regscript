import RegScript.RV.Verifier.Balance

/-! Resolve every load in the pooled epilogue against the RAM on return
from verify_input. In particular the output copy does not overwrite a
later source word and the restored registers come from the original saves. -/
namespace RegScript.RV64.Verifier.Pooled

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure Destinations (r : Registers) : Prop where
  balance : r 15+4 ≤ frame r ∨ r 2 ≤ r 15
  output : r 16 ≠ 0 → r 16+20 ≤ frame r ∨ r 2 ≤ r 16

variable {r s : Registers} {m : RAM} {ok : Nat}

private def safe (r : Registers) (m : RAM) : Event → Prop
  | .read n a v => frame r ≤ a ∧ a+n ≤ r 2 ∧ readLE m n a = v
  | .write n a _ => a+n ≤ frame r ∨ r 2 ≤ a

private theorem safe_reads {es : List Event}
    (events : ∀ e ∈ es, safe r m e) (t : RAM)
    (same : ∀ p, frame r ≤ p → p < r 2 → t p = m p) : consistent es t := by
  induction es generalizing t with
  | nil => trivial
  | cons e es ih =>
    rw [List.forall_mem_cons] at events
    cases e with
    | read n a v =>
      obtain ⟨lo, hi, val⟩ := events.1
      exact ⟨(read_same n a (fun p l h => same p (by omega) (by omega))).trans val,
        ih events.2 t same⟩
    | write n a v =>
      have away : a+n ≤ frame r ∨ r 2 ≤ a := events.1
      apply ih events.2
      intro p lo hi
      rw [store_outside _ _ _ _ _ (by omega), same p lo hi]

theorem commit_reads (h : Caller r) (dest : Destinations r)
    (savedWords : consistent (restoreReads r) m) (ok : Nat) :
    consistent (commit r m ok) m := by
  have top := h.top
  obtain ⟨ra, fp, s1, _⟩ := savedWords
  have read (i : Nat) (small : i ≤ 20) : safe r m (.read 4 (frame r+i) (field r m i)) :=
    ⟨by omega, by omega, rfl⟩
  have pop : ∀ e ∈ restoreReads r, safe r m e := by
    change readLE m 8 (frame r+40) = r 1 at ra
    change readLE m 8 (frame r+32) = r 8 at fp
    change readLE m 8 (frame r+24) = r 9 at s1
    simp only [restoreReads, Spill.loads, saved, List.map_cons, List.map_nil,
      List.forall_mem_cons, safe]
    exact ⟨⟨by omega, by omega, ra⟩, ⟨by omega, by omega, fp⟩, ⟨by omega, by omega, s1⟩, by simp⟩
  apply safe_reads (r := r) (m := m) _ _ (by intros; rfl)
  rw [commit, List.forall_mem_append, List.forall_mem_append]
  refine ⟨?_, ?_, pop⟩
  · simp only [List.forall_mem_cons]
    exact ⟨read 8 (by decide), dest.balance, by simp⟩
  split
  · simp
  · rename_i live
    have away := dest.output (not_or.mp live).1
    have store (i : Nat) (small : i ≤ 16) (v : Nat) : safe r m (.write 4 (r 16+i) v) := by
      rw [safe]
      omega
    simp only [copy, List.forall_mem_cons]
    exact ⟨read 20 (by decide), store 16 (by decide) _, read 4 (by decide),
      read 8 (by decide), read 12 (by decide), read 16 (by decide),
      store 0 (by decide) _, store 4 (by decide) _, store 8 (by decide) _,
      store 12 (by decide) _, by simp⟩

def updated (r : Registers) (m : RAM) (ok : Nat) : RAM :=
  let t := storeLE m 4 (r 15) (balance r m ok)
  if r 16 = 0 ∨ ok = 0 then t else
    let t := storeLE t 4 (r 16+16) (field r m 20)
    let t := storeLE t 4 (r 16) (field r m 4)
    let t := storeLE t 4 (r 16+4) (field r m 8)
    let t := storeLE t 4 (r 16+8) (field r m 12)
    storeLE t 4 (r 16+12) (field r m 16)

theorem commit_writes (r : Registers) (m : RAM) (ok : Nat) :
    applyStores (commit r m ok) m = updated r m ok := by
  unfold commit updated
  split <;> rfl

theorem drive_commit (h : Caller r) (dest : Destinations r)
    (savedWords : consistent (restoreReads r) m)
    (keep : Preserved (args r) s) (bit : s 10 = 0 ∨ s 10 = 1) (k : Nat) :
    let out := (execute rv code (k+23) 21 s).drive m
    Returned r (s 10) out.1 ∧ out.2 = updated r m (s 10) := by
  obtain ⟨done, ram⟩ := reaches_drive (commit_trace h (resumed keep) bit m k)
    (commit_reads h dest savedWords _)
  exact ⟨done, ram.trans (commit_writes ..)⟩

private theorem read_other (m : RAM) (a p v : Nat) (apart : p+4 ≤ a ∨ a+4 ≤ p) :
    readLE (storeLE m 4 a v) 4 p = readLE m 4 p :=
  read_same _ _ (fun _ _ _ => store_outside _ _ _ _ _ (by omega))

theorem balance_value (r : Registers) (m : RAM) (ok : Nat)
    (apart : r 16 = 0 ∨ r 16+20 ≤ r 15 ∨ r 15+4 ≤ r 16) :
    readLE (updated r m ok) 4 (r 15) = balance r m ok := by
  have fits : balance r m ok < 256^4 := by
    unfold balance
    split
    · decide
    · exact read_fits m 4 _
  unfold updated
  split
  · exact read_store _ _ _ _ fits
  · iterate 5 rw [read_other _ _ _ _ (by omega)]
    exact read_store _ _ _ _ fits

theorem receipt_value (present : r 16 ≠ 0) (success : ok = 1) (m : RAM) :
    ∀ i ∈ [0,4,8,12,16], readLE (updated r m ok) 4 (r 16+i) = field r m (4+i) := by
  have fits (i : Nat) : field r m i < 256^4 := read_fits m 4 _
  intro i hi
  unfold updated
  rw [if_neg (by omega)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  all_goals
    repeat rw [read_other _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (fits _)

end RegScript.RV64.Verifier.Pooled
