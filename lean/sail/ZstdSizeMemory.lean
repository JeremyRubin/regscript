import ZstdSize

/-! After a direct prefix, Input spans exactly the bytes after the
  CompactSize. Wide prefixes overwrite the cursor written by the initial
  tag read. Only Input and the tape pointer can change. -/
namespace RegScript.RV64.SailProof.ZstdOp

open RVPrefix
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {n base p tape : Nat} {field tail : List Byte} {m : RAM}

private def advance (m : RAM) (p data len : Nat) :=
  storeLE (storeLE m 8 p data) 8 (p+8) len

private theorem advance.keep (m : RAM) (p data len i : Nat) (away : p+16 ≤ i) :
    advance m p data len i = m i := by
  rw [advance, store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

private theorem endTag {minimum : Nat} (lower : minimum ≤ n) (small : n ≤ 131072) :
    checkedEvents p tape base n minimum tail = [.write 8 tape 0] := by
  rw [checkedEvents, if_neg (by omega), if_pos (by omega)]

private theorem assigned (h : SizeField n field) (small : n ≤ 131072) (pos : 0 < n)
    (source : base ≠ 0) (len : tail.length ≤ 131072) (m : RAM) (p tape : Nat) :
    ∃ before, (∀ i, p+16 ≤ i → before i = m i) ∧
      applyStores (events (field ++ tail) p tape base) m =
        storeLE (advance before p (base+field.length) tail.length) 8 tape 0 := by
  have := h.length
  have bound : ¬(field ++ tail).length ≥ 4000000 := by rw [List.length_append]; omega
  rw [events.eq_def, if_neg source, if_neg bound]
  cases h with
  | short tag lt eq =>
    refine ⟨m, fun _ _ => rfl, ?_⟩
    simp only [List.cons_append, List.nil_append]
    rw [tagEvents, eq, if_neg (by omega), if_pos lt]
    rfl
  | medium a b large eq =>
    refine ⟨_, advance.keep m p (base+1) (tail.length+2), ?_⟩
    simp only [List.cons_append, List.nil_append]
    rw [tagEvents, show (253 : Byte).toNat = 253 by rfl, if_neg (by decide), if_neg (by decide),
      lengthEvents, eq, endTag large small]
    rfl
  | long a b c d large eq =>
    refine ⟨_, advance.keep m p (base+1) (tail.length+4), ?_⟩
    simp only [List.cons_append, List.nil_append]
    rw [tagEvents, show (254 : Byte).toNat = 254 by rfl, if_neg (by decide), if_neg (by decide),
      lengthEvents, eq, endTag large small]
    rfl

theorem SizeField.ram (h : SizeField n field) (small : n ≤ 131072) (pos : 0 < n)
    (source : base ≠ 0) (len : tail.length ≤ 131072) (room : base+field.length < 2^64)
    (m : RAM) (p tape : Nat) (apart : p+16 ≤ tape) :
    let a := applyStores (events (field ++ tail) p tape base) m
    readLE a 8 p = base+field.length ∧ readLE a 8 (p+8) = tail.length ∧
      readLE a 8 tape = 0 ∧
      ∀ i, p+16 ≤ i → (i < tape ∨ tape+8 ≤ i) → a i = m i := by
  obtain ⟨before, same, eq⟩ := assigned h small pos source len m p tape
  dsimp only
  rw [eq]
  refine ⟨?_, ?_, read_store _ _ _ _ (by decide), ?_⟩
  · refine Eq.trans (read_same _ _ ?_) (read_store before _ _ _ room)
    intro i lo hi
    rw [store_outside _ _ _ _ _ (by omega), advance, store_outside _ _ _ _ _ (by omega)]
  · refine Eq.trans (read_same (other := advance before p (base+field.length) tail.length) _ _ ?_)
      (read_store _ _ _ _ (by omega))
    exact fun _ lo hi => store_outside _ _ _ _ _ (by omega)
  intro i lo away
  rw [store_outside _ _ _ _ _ away, advance.keep _ _ _ _ _ lo, same i lo]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
