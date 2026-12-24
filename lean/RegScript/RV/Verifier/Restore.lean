import RegScript.RV.Verifier.Pooled

/-! Shared epilogue of rs_verify_pooled. The receipt can occupy the
lower part of the 48-byte frame while saved words remain live. -/
namespace RegScript.RV64.Verifier.Pooled

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def restoreReads (r : Registers) := Spill.loads r (frame r) saved

def intact (r : Registers) (before after : RAM) : Prop :=
  ∀ p, frame r + 24 ≤ p → p < r 2 → after p = before p

def separate (r : Registers) (ptr len : Nat) : Prop :=
  ptr = 0 ∨ ptr + len ≤ frame r + 24 ∨ r 2 ≤ ptr

def stable (r s : Registers) : Prop :=
  ∀ i, volatile i = false → i ≠ 1 → i ≠ 2 → i ≠ 8 → i ≠ 9 → s i = r i

structure Caller (r : Registers) : Prop extends Bounds r where
  ret : ReturnAddress code.length (r 1)
  s0 : r 8 < 2^64
  s1 : r 9 < 2^64
  receipt : separate r (r 16) 20

variable {r s : Registers}

theorem Caller.top (h : Caller r) : frame r + 48 = r 2 :=
  Nat.sub_add_cancel h.room

theorem Caller.restore (h : Caller r) (m after : RAM)
    (unchanged : intact r (applyStores (Spill.saves r (frame r) saved) m) after) :
    consistent (restoreReads r) after := by
  let f := frame r
  let m1 := storeLE m 8 (f+40) (r 1)
  let m2 := storeLE m1 8 (f+32) (r 8)
  let m3 := storeLE m2 8 (f+24) (r 9)
  have eq (p : Nat) (lo : f+24 ≤ p) (hi : p < f+48) : after p = m3 p :=
    unchanged p lo (h.top ▸ hi)
  refine ⟨?_, ?_, ?_, trivial⟩
  · refine Eq.trans (read_same (other := m1) _ _ ?_) (read_store _ _ _ _ h.ret.fits)
    intro p lo hi
    change f+40 ≤ p at lo
    change p < f+40+8 at hi
    rw [eq p (by omega) (by omega)]
    unfold m3 m2
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  · refine Eq.trans (read_same (other := m2) _ _ ?_) (read_store _ _ _ _ h.s0)
    intro p lo hi
    change f+32 ≤ p at lo
    change p < f+32+8 at hi
    rw [eq p (by omega) (by omega)]
    exact store_outside _ _ _ _ _ (by omega)
  · refine Eq.trans (read_same (other := m3) _ _ ?_) (read_store _ _ _ _ h.s1)
    intro p lo hi
    change f+24 ≤ p at lo
    change p < f+24+8 at hi
    exact eq p lo (by omega)

theorem clear_intact {p : Nat} (m : RAM) (away : separate r p 20) :
    intact r m (clearReceipt m p) := by
  intro q lo hi
  unfold separate at away
  unfold clearReceipt
  split
  · rfl
  · iterate 5 rw [store_outside _ _ _ _ _ (by omega)]

private theorem pop (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+5) 43 s =
      Spill.restore a (s 2) (fun t =>
        dispatch code.length (jalrTarget (t 1) 0) (put t 2 (a.plus (t 2) 48))
          (execute a code k)) saved s := by rfl

theorem restore (h : Caller r) (sp : s 2 = frame r) (keep : stable r s) (k : Nat) :
    (execute rv code (k+5) 43 s).reaches (restoreReads r) (Returned r (s 10)) := by
  rw [pop, sp]
  apply Spill.restore_eq (span := 48)
  · have top := h.top
    have := h.stack
    omega
  · simp only [saved, List.mem_cons, List.not_mem_nil, or_false]
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, h.ret.fits⟩
    · exact ⟨by decide, h.s0⟩
    · exact ⟨by decide, h.s1⟩
  · have add : rv.plus (Spill.reset r saved s 2) 48 = r 2 := by
      change (s 2 + 48) % 2^64 = r 2
      rw [sp, h.top, Nat.mod_eq_of_lt h.stack]
    rw [add]
    refine return_to_caller (s := put (Spill.reset r saved s) 2 (r 2))
      (value := s 10) h.ret ?_ rfl (execute rv code k)
    intro i hv
    by_cases isSp : i = 2
    · subst i
      rfl
    rw [put, if_neg isSp]
    apply Spill.reset_eq
    by_cases slot : i = 1 ∨ i = 8 ∨ i = 9
    · exact Or.inr (by simpa [saved] using slot)
    · exact Or.inl (keep i hv (by omega) isSp (by omega) (by omega))

end RegScript.RV64.Verifier.Pooled
