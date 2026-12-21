import RegScript.RV.Match.Advance
import RegScript.RV.Match.Frame
import RegScript.RV.Match.Context

namespace RegScript.RVPagedMatch
open RV64 RV64.FullFrame

set_option maxRecDepth 8192

private theorem final_trace {r s : Registers} {f out pos n size k : Nat}
    (frame : CopyFrame r f out n s) (piece : s 8 = n)
    (addr : ReturnAddress code.length (r 1)) (space : f+112 < 2^64)
    (stack : f+112 = r 2) (fits : ∀ i, r i < 2^64) (record : out+184 ≤ 2^64)
    (within : pos+n ≤ size) (cap : size ≤ 4000000) :
    (execute rv code (k+16+12) 194 s).reaches
      (advanceEvents out pos n size 0 ++ loads r f) (Returned r 1) := by
  refine @advance_next s (k+16) out pos n n size 0 (loads r f) (Returned r 1)
    (by omega) (by decide) within cap frame.output piece frame.length
    (Nat.le_refl _) (by omega) (by simp [Visit]) ?_
  intro j t fuel keep _
  rw [if_pos rfl]
  obtain ⟨tail, rfl⟩ : ∃ a, j = a+16 := ⟨j-16, by omega⟩
  have sp := (keep 2 (by decide) (by decide)).trans frame.sp
  have flag := (keep 19 (by decide) (by decide)).trans frame.flag
  refine @leave_saved t r tail f 1 addr space stack fits sp ?_ flag
  intro i stable
  exact (keep i (by omega) (by omega)).trans (frame.fixed i stable)

private theorem final_memory {r : Registers} {f out pos n size : Nat} {original m : RAM}
    (fits : ∀ i, r i < 2^64) (output : f+112 ≤ out ∨ out+184 ≤ f)
    (cursor : readLE m 4 (out+8) = pos) (quiet : readLE m 8 (out+160) = 0)
    (agree : ∀ p, f ≤ p → p < f+112 → m p = applyStores (saves r f) original p) :
    consistent (advanceEvents out pos n size 0 ++ loads r f) m ∧
    applyStores (advanceEvents out pos n size 0 ++ loads r f) m =
      storeLE m 4 (out+8) (pos+n) := by
  have restored : consistent (loads r f) (storeLE m 4 (out+8) (pos+n)) := by
    refine loads_consistent (mem := original) fits ?_
    intro p lo hi
    rw [store_outside _ _ _ _ _ (by omega), agree p lo hi]
  rw [advanceEvents, if_neg (by simp)]
  exact ⟨⟨cursor, quiet, restored⟩, applyStores_loads r f _⟩

/-- After the final fragment, a null visitor skips both the size load and
the callback. The sole store is the position update. The epilogue reads
the frame saved before the copies and returns success to the caller. -/
theorem settle {r s : Registers} {f out pos n size fuel : Nat} {original m : RAM}
    (frame : CopyFrame r f out n s) (piece : s 8 = n) (enough : 28 ≤ fuel)
    (addr : ReturnAddress code.length (r 1)) (space : f+112 < 2^64)
    (stack : f+112 = r 2) (fits : ∀ i, r i < 2^64) (record : out+184 ≤ 2^64)
    (output : f+112 ≤ out ∨ out+184 ≤ f)
    (cursor : readLE m 4 (out+8) = pos) (quiet : readLE m 8 (out+160) = 0)
    (within : pos+n ≤ size) (cap : size ≤ 4000000)
    (agree : ∀ p, f ≤ p → p < f+112 → m p = applyStores (saves r f) original p) :
    Returned r 1 ((execute rv code fuel 194 s).drive m).1 ∧
    ((execute rv code fuel 194 s).drive m).2 = storeLE m 4 (out+8) (pos+n) := by
  have trace := final_trace (k := fuel-28) frame piece addr space stack fits record within cap
  rw [show fuel-28+16+12 = fuel by omega] at trace
  have memory := final_memory (size := size) (n := n) fits output cursor quiet agree
  have result := reaches_drive trace memory.1
  exact ⟨result.1, result.2.trans memory.2⟩

end RegScript.RVPagedMatch
