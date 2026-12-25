import RegScript.RVRam

/-! A Reader and the unread bytes of its active range. Only the
position word changes when a span is skipped. A byte read also
writes a one-byte result outside the range and the reader. -/
namespace RegScript.RV64.Verifier

theorem read_disjoint (m : RAM) (n d v k p : Nat) (away : p+k ≤ d ∨ d+n ≤ p) :
    readLE (storeLE m n d v) k p = readLE m k p :=
  read_same _ _ fun _ _ _ => store_outside _ _ _ _ _ (by omega)

structure OperandReader (rd ptr len : Nat) (m : RAM) (bs : List UInt8) : Prop where
  room : rd+24 ≤ 2^64
  range : ptr+len ≤ 2^64
  separate : ptr+len ≤ rd ∨ rd+24 ≤ ptr
  remaining : bs.length ≤ len
  data : readLE m 8 rd = ptr
  size : readLE m 8 (rd+8) = len
  pos : readLE m 8 (rd+16) = len-bs.length
  bytes : ∀ i b, bs[i]? = some b → readLE m 1 (ptr+(len-bs.length)+i) = b.toNat

namespace OperandReader

variable {rd ptr len k : Nat} {m a : RAM} {bs : List UInt8} {b : UInt8}

theorem fits (h : OperandReader rd ptr len m bs) : len < 2^64 :=
  h.size ▸ read_fits m 8 (rd+8)

theorem keep (h : OperandReader rd ptr len m bs)
    (same : ∀ p, (rd ≤ p ∧ p < rd+24) ∨ (ptr ≤ p ∧ p < ptr+len) → a p = m p) :
    OperandReader rd ptr len a bs := by
  refine ⟨h.room, h.range, h.separate, h.remaining, ?_, ?_, ?_, ?_⟩
  · exact (read_same _ _ fun p _ _ => same p (Or.inl (by omega))).trans h.data
  · exact (read_same _ _ fun p _ _ => same p (Or.inl (by omega))).trans h.size
  · exact (read_same _ _ fun p _ _ => same p (Or.inl (by omega))).trans h.pos
  intro i x found
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp found
  have := h.remaining
  exact (read_same _ _ fun p _ _ => same p (Or.inr (by omega))).trans (h.bytes i x found)

def advance (rd len : Nat) (bs : List UInt8) (k : Nat) (m : RAM) :=
  storeLE m 8 (rd+16) (len-bs.length+k)

theorem skip (h : OperandReader rd ptr len m bs) (ok : k ≤ bs.length) :
    OperandReader rd ptr len (advance rd len bs k m) (bs.drop k) := by
  have := h.fits
  have := h.remaining
  have := h.separate
  have length := List.length_drop (l := bs) (i := k)
  have next : len-(bs.drop k).length = len-bs.length+k := by omega
  refine ⟨h.room, h.range, h.separate, by omega, ?_, ?_, ?_, ?_⟩
  · exact (read_disjoint _ _ _ _ _ _ (by omega)).trans h.data
  · exact (read_disjoint _ _ _ _ _ _ (by omega)).trans h.size
  · rw [next]
    exact read_store _ 8 _ _ (by change len-bs.length+k < 2^64; omega)
  intro i x found
  rw [List.getElem?_drop] at found
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp found
  rw [next, show ptr+(len-bs.length+k)+i = ptr+(len-bs.length)+(k+i) by omega]
  exact (read_disjoint _ _ _ _ _ _ (by omega)).trans (h.bytes _ _ found)

theorem head (h : OperandReader rd ptr len m (b :: bs)) :
    readLE m 1 (ptr+(len-(b :: bs).length)) = b.toNat := h.bytes 0 b rfl

theorem byte (h : OperandReader rd ptr len m (b :: bs)) (dst : Nat)
    (reader : dst < rd ∨ rd+24 ≤ dst) (data : dst < ptr ∨ ptr+len ≤ dst) :
    OperandReader rd ptr len (storeLE (advance rd len (b :: bs) 1 m) 1 dst b.toNat) bs := by
  have out := h.skip (k := 1) (by simp)
  rw [List.drop_succ_cons, List.drop_zero] at out
  exact out.keep fun _ _ => store_outside _ _ _ _ _ (by omega)

end OperandReader
end RegScript.RV64.Verifier
