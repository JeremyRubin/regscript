import RegScript.RVUleb
import RegScript.RVRam

namespace RegScript.RVUleb
open RV64
open Compute (Byte)

/-- The reader's mutable cursor is disjoint from the digits. -/
private theorem consume {m : RAM} {r data pos : Nat} {wire : List Byte}
    (length : pos+wire.length < 2^64)
    (apart : data+pos+wire.length ≤ r+16 ∨ r+24 ≤ data+pos)
    (bytes : ∀ i b, wire[i]? = some b → readLE m 1 (data+pos+i) = b.val)
    (cursor : readLE m 8 (r+16) = pos) :
    let es := visits r data pos wire
    let after := applyStores es m
    consistent es m ∧ readLE after 8 (r+16) = pos+wire.length ∧
      ∀ p, p < r+16 ∨ r+24 ≤ p → after p = m p := by
  induction wire generalizing pos m with
  | nil => exact ⟨trivial, cursor, fun _ _ => rfl⟩
  | cons b bs ih =>
    simp only [List.length_cons] at apart length
    let next := storeLE m 8 (r+16) (pos+1)
    have same (i : Nat) (hi : i ≤ bs.length) :
        readLE next 1 (data+pos+i) = readLE m 1 (data+pos+i) :=
      read_same _ _ fun _ _ _ => store_outside _ _ _ _ _ (by omega)
    have tail (i : Nat) (x : Byte) (ok : bs[i]? = some x) :
        readLE next 1 (data+(pos+1)+i) = x.val := by
      obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp ok
      rw [show data+(pos+1)+i = data+pos+(i+1) by omega, same _ (by omega)]
      exact bytes (i+1) x (by simpa using ok)
    have updated : readLE next 8 (r+16) = pos+1 :=
      read_store _ _ _ _ (by change pos+1 < 2^64; omega)
    obtain ⟨reads, stop, keep⟩ := ih (by omega) (by omega) tail updated
    refine ⟨⟨(same 0 (by omega)).trans (bytes 0 b rfl), reads⟩, ?_, ?_⟩
    · rw [List.length_cons, show pos+(bs.length+1) = pos+1+bs.length by omega]
      exact stop
    intro p away
    exact (keep p away).trans (store_outside _ _ _ _ _ (by omega))

/-- All reads in the transcript come from the initial reader and
digits. On success, recover both the stored word and the final cursor.
On rejection, the output is untouched and the cursor still advances. -/
theorem memory {m : RAM} {r out data pos n : Nat} {wire : List Byte} {result : Option Nat}
    (length : pos+wire.length < 2^64) (count : n ≤ wire.length)
    (apart : data+pos+wire.length ≤ r+16 ∨ r+24 ≤ data+pos)
    (dst : out+4 ≤ r+16 ∨ r+24 ≤ out)
    (bytes : ∀ i b, wire[i]? = some b → readLE m 1 (data+pos+i) = b.val)
    (src : readLE m 8 r = data) (len : readLE m 8 (r+8) = pos+wire.length)
    (cursor : readLE m 8 (r+16) = pos) (small : ∀ v, result = some v → v < 2^32) :
    let es := events r out data pos wire n result
    let after := applyStores es m
    consistent es m ∧ readLE after 8 (r+16) = pos+n ∧
      (∀ v, result = some v → readLE after 4 out = v) ∧
      ∀ p, (p < r+16 ∨ r+24 ≤ p) → (result = none ∨ p < out ∨ out+4 ≤ p) → after p = m p := by
  have taken : (wire.take n).length = n := by simp [Nat.min_eq_left count]
  have dataAt (i : Nat) (x : Byte) (h : (wire.take n)[i]? = some x) :
      readLE m 1 (data+pos+i) = x.val := by
    rw [List.getElem?_take] at h
    split at h
    · exact bytes i _ h
    · contradiction
  have h := consume (r := r) (by omega) (by omega) dataAt cursor
  dsimp only at h
  rw [taken] at h
  obtain ⟨good, stop, keep⟩ := h
  have start : consistent ([.read 8 (r+8) (pos+wire.length), .read 8 (r+16) pos] ++
      (if wire.isEmpty then [] else [.read 8 r data])) m := by
    split
    · exact ⟨len, cursor, trivial⟩
    · exact ⟨len, cursor, src, trivial⟩
  have first : applyStores ([.read 8 (r+8) (pos+wire.length), .read 8 (r+16) pos] ++
      (if wire.isEmpty then [] else [.read 8 r data])) m = m := by split <;> rfl
  dsimp only [events]
  generalize ([Event.read 8 (r+8) (pos+wire.length), .read 8 (r+16) pos] ++
      (if wire.isEmpty then [] else [.read 8 r data])) = init at start first ⊢
  simp only [consistent_append, stores_append, first]
  cases result with
  | none => exact ⟨⟨⟨start, good⟩, trivial⟩, stop, by simp, fun p away _ => keep p away⟩
  | some v =>
    refine ⟨⟨⟨start, good⟩, trivial⟩, ?_, ?_, ?_⟩
    · refine Eq.trans (read_same _ _ ?_) stop
      exact fun _ _ _ => store_outside _ _ _ _ _ (by omega)
    · intro y eq
      rw [← Option.some.inj eq]
      exact read_store _ _ _ _ (small _ rfl)
    intro p away separate
    exact (store_outside _ _ _ _ _ (by simp at separate; omega)).trans (keep p away)

end RegScript.RVUleb
