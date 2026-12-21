import RegScript.RVDestinationMemory

namespace RegScript.RVEmitLiterals
open RV64 Zstd
open RVDestination (Initial post ownerPtr)

/-- Output fields that neither destination lookup nor advancing a literal
piece changes. Validity of a callback address is a separate call-site check. -/
structure OutputFields (mem : RAM) (out size visitor ctx last : Nat) : Prop where
  sizeField : readLE mem 4 (out+12) = size
  pointer : readLE mem 8 (out+160) = visitor
  arg : readLE mem 8 (out+168) = ctx
  lastUse : readLE mem 8 (out+176) = last

variable {mem after m : RAM} {out size visitor ctx last : Nat}

private theorem OutputFields.preserve (fields : OutputFields mem out size visitor ctx last)
    (keep : ∀ p, (out+12 ≤ p ∧ p < out+16 ∨ out+160 ≤ p ∧ p < out+184) → m p = mem p) :
    OutputFields m out size visitor ctx last where
  sizeField := (read_same _ _ fun p _ _ => keep p (by omega)).trans fields.sizeField
  pointer := (read_same _ _ fun p _ _ => keep p (by omega)).trans fields.pointer
  arg := (read_same _ _ fun p _ _ => keep p (by omega)).trans fields.arg
  lastUse := (read_same _ _ fun p _ _ => keep p (by omega)).trans fields.lastUse

theorem OutputFields.same (fields : OutputFields mem out size visitor ctx last)
    (record : ∀ p, out ≤ p → p < out+184 → m p = mem p) :
    OutputFields m out size visitor ctx last :=
  fields.preserve fun p _ => record p (by omega) (by omega)

/-- Literal writes preserve the installed page and all output fields.
At an exact boundary the callback still observes the completed page,
and the next lookup may replace it. -/
theorem output_step {tape : ByteArray} {base start pos n : Nat}
    (init : Initial mem tape out base start pos) (updated : post mem after tape out base pos)
    (fields : OutputFields mem out size visitor ctx last)
    (record : ∀ p, out ≤ p → p < out+184 → m p = after p)
    (schedule : ∀ p, start ≤ p → p < start+tape.size → m p = after p)
    (separate : out+184 ≤ start ∨ start+tape.size ≤ out)
    (nonempty : 0 < n) (inside : n ≤ 2048-pos%2048) (small : pos+n ≤ 4000000) :
    let next := storeLE m 4 (out+8) (pos+n)
    readLE m 4 (out+8) = pos ∧
      readLE m 8 (out+152) = base + pageSlot wordRead tape (pos/2048)*2048 ∧
      OutputFields m out size visitor ctx last ∧
      Initial next tape out base start (pos+n) ∧
      OutputFields next out size visitor ctx last := by
  intro next
  have visible : OutputFields m out size visitor ctx last :=
    fields.preserve fun p _ => (record p (by omega) (by omega)).trans (updated.outside p (by omega))
  have fixed (p : Nat) (lo : out ≤ p) (hi : p < out+24) : m p = mem p :=
    (record p lo (by omega)).trans (updated.outside p (by omega))
  have current : readLE m 8 (out+152) = base + pageSlot wordRead tape (pos/2048)*2048 :=
    (read_same _ _ fun p _ _ => record p (by omega) (by omega)).trans updated.2.1
  have kept (p : Nat) (away : p < out+8 ∨ out+12 ≤ p) : next p = m p :=
    store_outside _ _ _ _ _ away
  refine ⟨(read_same _ _ fun p _ _ => fixed p (by omega) (by omega)).trans init.position,
    current, visible, ?_, visible.preserve fun p _ => kept p (by omega)⟩
  refine ⟨read_store _ _ _ _ (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · exact (read_same _ _ fun p _ _ =>
      (kept p (by omega)).trans (fixed p (by omega) (by omega))).trans init.buffer
  · exact (read_same _ _ fun p _ _ =>
      (kept p (by omega)).trans (fixed p (by omega) (by omega))).trans init.pointer
  · intro j hj
    rw [kept _ (by omega), schedule _ (by omega) (by omega), updated.outside _ (by omega)]
    exact init.bytes j hj
  · intro interior
    rw [show (pos+n)/2048 = pos/2048 by omega]
    exact (read_same _ _ fun p _ _ => kept p (by omega)).trans current
  · rw [show (pos+n+2047)/2048 = pos/2048+1 by omega]
    intro s i bound owns
    refine Eq.trans (read_same _ _ ?_) (updated.2.2 s i bound owns)
    intro p lo hi
    unfold ownerPtr at lo hi
    exact (kept p (by omega)).trans (record p (by omega) (by omega))

end RegScript.RVEmitLiterals
