import RegScript.RV.Verifier.OperandReader
import RegScript.RVReaderCompact

/-! All CompactSize loads see the input bytes, even when they follow
both cursor stores. A failed parse can change the output word. -/
namespace RegScript.RV64.Verifier.Compact

open RVReader

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {rd dst p n : Nat} {m : RAM} {bs : List UInt8}

def after (rd dst p n : Nat) (bs : List UInt8) (m : RAM) :=
  applyStores (compactEvents rd dst p (n-bs.length) bs) m

private theorem payload_ok (p : Nat)
    (bytes : ∀ i b, bs[i]? = some b → readLE m 1 (p+i) = b.toNat) :
    consistent (payloadReads p bs) m := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    rw [payloadReads, consistent]
    refine ⟨bytes 0 b rfl, ih (p+1) ?_⟩
    intro i x found
    rw [show p+1+i = p+(i+1) by omega]
    exact bytes (i+1) x found

theorem payload_stores (p : Nat) (bs : List UInt8) (m : RAM) :
    applyStores (payloadReads p bs) m = m := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih => exact ih (p+1)

/-- A cursor write only needs to clear the unread suffix. -/
theorem memoryOfSuffix (left : bs.length ≤ n) (data : readLE m 8 rd = p)
    (len : readLE m 8 (rd+8) = n) (idx : readLE m 8 (rd+16) = n-bs.length)
    (bytes : ∀ i b, bs[i]? = some b → readLE m 1 (p+(n-bs.length)+i) = b.toNat)
    (safe : ∀ i, p+(n-bs.length) ≤ i → i < p+n → i < rd+16 ∨ rd+24 ≤ i) (dst : Nat) :
    consistent (compactEvents rd dst p (n-bs.length) bs) m := by
  have size := Nat.sub_add_cancel left
  cases bs with
  | nil =>
    exact ⟨len.trans size.symm, idx, trivial⟩
  | cons tag tail =>
    let pos := n-(tag::tail).length
    change readLE m 8 (rd+8) = pos+(tag::tail).length ∧ readLE m 8 (rd+16) = pos ∧
      readLE m 8 rd = p ∧ readLE (storeLE m 8 (rd+16) (pos+1)) 1 (p+pos) = tag.toNat ∧
      consistent (tailEvents rd dst p pos tag tail) (storeLE m 8 (rd+16) (pos+1))
    have bound : pos+tail.length+1 = n := by rw [List.length_cons] at size; unfold pos; omega
    have clear (i : Nat) (ok : i < (tag::tail).length) :
        p+pos+i+1 ≤ rd+16 ∨ rd+24 ≤ p+pos+i := by
      have := safe (p+pos+i) (by unfold pos; omega) (by unfold pos; omega)
      omega
    have first := clear 0 (by simp)
    refine ⟨len.trans size.symm, idx, data,
      (read_disjoint _ _ _ _ _ _ (by omega)).trans (bytes 0 tag rfl), ?_⟩
    unfold tailEvents
    split
    · trivial
    dsimp only
    split
    · rw [consistent, consistent_append]
      refine ⟨payload_ok _ ?_, trivial⟩
      intro i b found
      rw [List.getElem?_take] at found
      split at found
      · have := (List.getElem?_eq_some_iff.mp found).1
        have := clear (i+1) (by simp; omega)
        rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega),
          show p+(pos+1)+i = p+pos+(i+1) by omega]
        exact bytes (i+1) b found
      contradiction
    trivial

theorem memory (h : OperandReader rd p n m bs) (dst : Nat) :
    consistent (compactEvents rd dst p (n-bs.length) bs) m := by
  exact memoryOfSuffix h.remaining h.data h.size h.pos h.bytes
    (fun i lo hi => by have := h.separate; omega) dst

theorem outside (i : Nat) (cursor : i < rd+16 ∨ rd+24 ≤ i)
    (output : i < dst ∨ dst+8 ≤ i) : after rd dst p n bs m i = m i := by
  cases bs with
  | nil => rfl
  | cons tag tail =>
    simp only [after, compactEvents, header, visit, List.cons_append, List.nil_append,
      applyStores, tailEvents]
    split
    · rw [applyStores, applyStores, store_outside _ _ _ _ _ output,
        store_outside _ _ _ _ _ cursor]
    split
    · rw [applyStores, stores_append, payload_stores, applyStores, applyStores,
        store_outside _ _ _ _ _ output, store_outside _ _ _ _ _ cursor,
        store_outside _ _ _ _ _ cursor]
    exact store_outside _ _ _ _ _ cursor

end RegScript.RV64.Verifier.Compact
