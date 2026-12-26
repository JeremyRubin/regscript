import WalkDequeState

/-! Bytes backing the unread suffix of Machine.stream. The descriptor
  keeps the original pointer even when the cursor advances. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {m a : RAM} {v : Registers} {p len pos : Nat}
  {xs ys : List UInt8}

structure StreamPayload (domain : Nat → Prop) (m : RAM) (p : Nat) (xs : List UInt8) : Prop where
  mapped : Mapped domain xs.length p
  endPtr : p + xs.length ≤ 2^64
  bytes : ∀ i b, xs[i]? = some b → readLE m 1 (p + i) = b.toNat

structure StreamView (domain : Nat → Prop) (v : Registers) (m : RAM)
    (p len pos : Nat) (xs : List UInt8) : Prop extends StreamCounters v m len pos where
  pointer : readLE m 8 (v 10+40) = p
  nonnull : len ≠ 0 → p ≠ 0
  remaining : len = pos + xs.length
  payload : StreamPayload domain m (p+pos) xs

theorem StreamPayload.keep (h : StreamPayload domain m p xs)
    (same : ∀ k, p ≤ k → k < p+xs.length → a k = m k) :
    StreamPayload domain a p xs := by
  refine { h with bytes := ?_ }
  intro i b eq
  have : i < xs.length := (List.getElem?_eq_some_iff.mp eq).choose
  exact (read_same _ _ fun k lo hi => same k (by omega) (by omega)).trans (h.bytes i b eq)

theorem StreamPayload.split (h : StreamPayload domain m p (xs ++ ys)) :
    StreamPayload domain m p xs ∧ StreamPayload domain m (p+xs.length) ys := by
  have := h.endPtr
  rw [List.length_append] at this
  refine ⟨⟨fun k lo hi => h.mapped k lo (by rw [List.length_append]; omega), by omega, ?_⟩,
    ⟨fun k lo hi => h.mapped k (by omega) (by rw [List.length_append]; omega), by omega, ?_⟩⟩
  · intro i b eq
    have : i < xs.length := (List.getElem?_eq_some_iff.mp eq).choose
    exact h.bytes i b (by rw [List.getElem?_append_left this, eq])
  intro i b eq
  rw [Nat.add_assoc]
  exact h.bytes (xs.length + i) b (by rw [List.getElem?_append_right (by omega)]; simpa using eq)

theorem StreamView.keep (h : StreamView domain v m p len pos xs)
    (fields : ∀ k, v 10+40 ≤ k → k < v 10+64 → a k = m k)
    (data : ∀ k, p+pos ≤ k → k < p+len → a k = m k) :
    StreamView domain v a p len pos xs := by
  have := h.remaining
  exact ⟨h.toStreamCounters.keep (fun k lo hi => fields k (by omega) hi),
    (read_same _ _ (fun k lo hi => fields k lo (by omega))).trans h.pointer,
    h.nonnull, h.remaining, h.payload.keep fun k lo hi => data k lo (by omega)⟩

theorem StreamView.consume (h : StreamView domain v m p len pos (xs ++ ys))
    (fields : ∀ k, v 10+40 ≤ k → k < v 10+56 → a k = m k)
    (next : readLE a 8 (v 10+56) = pos + xs.length)
    (data : ∀ k, p+pos+xs.length ≤ k → k < p+len → a k = m k) :
    StreamPayload domain m (p+pos) xs ∧ StreamView domain v a p len (pos+xs.length) ys := by
  have := h.remaining
  rw [List.length_append] at this
  obtain ⟨first, rest⟩ := h.payload.split
  have counter : StreamCounters v a len (pos+xs.length) :=
    ⟨(read_same 8 (v 10+48) (fun k lo hi => fields k (by omega) (by omega))).trans h.size, next⟩
  refine ⟨first, counter,
    (read_same _ _ (fun k lo hi => fields k lo (by omega))).trans h.pointer,
    h.nonnull, by omega, ?_⟩
  rw [← Nat.add_assoc]
  exact rest.keep fun k lo hi => data k lo (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
