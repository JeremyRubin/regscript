import ExecSegmentPluralMemory

/-! Preserve the completed prefix across reader and count updates.
  An ordinary selector appends one span. A plural selector appends a suffix. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {valid : Nat → Nat → Prop} {t : Registers}
  {m a : RAM} {ptr p : Nat} {xs : Bytes} {front suffix : List Bytes}

theorem Descriptors.nil : Descriptors domain m ptr [] valid := by
  intro j bs h
  simp at h

theorem Descriptors.keep (table : Descriptors domain m ptr front valid)
    (same : ∀ r, ptr ≤ r → r < ptr+16*front.length → a r = m r)
    (bytes : ∀ p len, valid p len → ∀ r, p ≤ r → r < p+len → a r = m r) :
    Descriptors domain a ptr front valid := by
  intro j bs item
  have := (List.getElem?_eq_some_iff.mp item).choose
  obtain ⟨q, addr, size, borrowed, bound, ok⟩ := table j bs item
  exact ⟨q, (read_same _ _ (fun r lo hi => same r (by omega) (by omega))).trans addr,
    (read_same _ _ (fun r lo hi => same r (by omega) (by omega))).trans size,
    borrowed.keep (bytes _ _ ok), bound, ok⟩

theorem Descriptors.append (left : Descriptors domain m ptr front valid)
    (right : Descriptors domain m (ptr+16*front.length) suffix valid) :
    Descriptors domain m ptr (front ++ suffix) valid := by
  intro j bs item
  by_cases early : j < front.length
  · rw [List.getElem?_append_left early] at item
    exact left j bs item
  rw [List.getElem?_append_right (Nat.le_of_not_gt early)] at item
  rw [show ptr+16*j = ptr+16*front.length+16*(j-front.length) by omega]
  exact right _ bs item

theorem Descriptors.singleton
    (borrowed : SourceOp.Borrow domain (SourceOp.output t p xs.length m) p xs)
    (bound : xs.length ≤ 520) (ok : valid p xs.length) :
    Descriptors domain (SourceOp.output t p xs.length m) (t 12) [xs] valid := by
  intro j bs item
  cases j with
  | zero =>
    have eq : xs = bs := Option.some.inj item
    subst bs
    have := borrowed.room
    obtain ⟨addr, size⟩ := SourceOp.output.fields (v := t) (m := m)
      (show p < 2^64 by omega) (show xs.length < 2^64 by omega)
    exact ⟨p, addr, size, borrowed, bound, ok⟩
  | succ j => simp at item

theorem Descriptors.tail (table : Descriptors domain m ptr (xs::suffix) valid) :
    Descriptors domain m (ptr+16) suffix valid := by
  intro j bs item
  rw [show ptr+16+16*j = ptr+16*(j+1) by omega]
  exact table (j+1) bs item

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
