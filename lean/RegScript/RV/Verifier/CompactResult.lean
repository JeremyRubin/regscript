import RegScript.RV.Verifier.CompactMemory

/-! On success the linked CompactSize stores give the canonical
value and a valid reader for precisely the remaining bytes. -/
namespace RegScript.RV64.Verifier.Compact

open RVReader

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {rd dst p n : Nat} {m : RAM} {bs : List UInt8}

/-- The parsed value and the updated cursor do not depend on any
    bytes preceding the current reader position. -/
theorem result (m : RAM) (left : bs.length ≤ n) (bound : n < 2^64)
    (away : dst+8 ≤ rd ∨ rd+24 ≤ dst)
    {value : Nat} {rest : List UInt8} (parsed : VM.readCompact bs = some (value, rest)) :
    let a := after rd dst p n bs m
    readLE a 8 (rd+16) = n-rest.length ∧ readLE a 8 dst = value := by
  dsimp only
  cases bs with
  | nil => contradiction
  | cons tag tail =>
    obtain ⟨_, _, fits⟩ := compact_bounds tag tail rest value parsed
    obtain ⟨suffix, events⟩ := compact_success rd dst p (n-(tag::tail).length) tag tail rest value parsed
    rw [suffix, List.length_drop]
    unfold after
    rw [events]
    simp only [header, visit, List.cons_append, List.nil_append, applyStores]
    split
    · rename_i one
      rw [List.nil_append, applyStores, applyStores, read_disjoint _ _ _ _ _ _ (by omega),
        read_store _ 8 _ _ (by change _ < 2^64; omega), read_store _ 8 _ _ fits]
      omega
    rw [List.cons_append, applyStores, stores_append, payload_stores, applyStores, applyStores,
      read_disjoint _ _ _ _ _ _ (by omega), read_store _ 8 _ _ (by change _ < 2^64; omega),
      read_store _ 8 _ _ fits]
    omega

theorem success (h : OperandReader rd p n m bs)
    (away : dst+8 ≤ rd ∨ rd+24 ≤ dst) (other : dst+8 ≤ p ∨ p+n ≤ dst)
    {value : Nat} {rest : List UInt8} (parsed : VM.readCompact bs = some (value, rest)) :
    let a := after rd dst p n bs m
    OperandReader rd p n a rest ∧ readLE a 8 dst = value := by
  cases bs with
  | nil => contradiction
  | cons tag tail =>
    obtain ⟨_, count, _⟩ := compact_bounds tag tail rest value parsed
    obtain ⟨suffix, _⟩ := compact_success rd dst p (n-(tag::tail).length) tag tail rest value parsed
    have advance := h.skip count
    rw [← suffix] at advance
    let a := after rd dst p n (tag::tail) m
    have same (i : Nat) (outsideCursor : i < rd+16 ∨ rd+24 ≤ i)
        (out : i < dst ∨ dst+8 ≤ i) : a i = m i := outside _ outsideCursor out
    have written := result (p := p) m h.remaining h.fits away parsed
    have := h.separate
    have := advance.remaining
    refine ⟨⟨h.room, h.range, h.separate, advance.remaining,
      (read_same _ _ fun i _ _ => same i (by omega) (by omega)).trans h.data,
      (read_same _ _ fun i _ _ => same i (by omega) (by omega)).trans h.size,
      written.1, ?_⟩, written.2⟩
    intro i b found
    have := (List.getElem?_eq_some_iff.mp found).1
    refine (read_same _ _ ?_).trans (advance.bytes _ _ found)
    intro j lo hi
    exact (same j (by omega) (by omega)).trans (store_outside _ _ _ _ _ (by omega)).symm

end RegScript.RV64.Verifier.Compact
