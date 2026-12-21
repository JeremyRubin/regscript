import RegScript.RV.Emit.Preserve

namespace RegScript.RVEmitLiterals
open RV64 Zstd.LiteralSource

variable {m after : RAM} {sp out lit base cap header left : Nat} {ss : List Segment}

private theorem buffer_only (loaded : Loaded m sp out lit base cap header left ss)
    (apart : lit+92 ≤ base ∨ base+cap ≤ lit)
    (keep : ∀ p, p < base ∨ base+cap ≤ p → after p = m p) :
    Loaded after sp out lit base cap header left ss := by
  have record {w p : Nat} (lo : lit ≤ p) (hi : p+w ≤ lit+92) :
      readLE after w p = readLE m w p :=
    read_same _ _ fun i _ _ => keep i (by omega)
  have flat {src len kind : Nat} (h : Flat m sp out lit base cap src len left kind) :
      Flat after sp out lit base cap src len left kind :=
    { h with
      pointer := (record (by omega) (by omega)).trans h.pointer
      mode := (record (by omega) (by omega)).trans h.mode
      count := (record (by omega) (by omega)).trans h.count }
  cases loaded with
  | empty count => exact .empty ((record (by omega) (by omega)).trans count)
  | plain raw fits backed =>
    refine .plain (flat raw) fits ⟨backed.1, ?_⟩
    intro i hi
    have := raw.buffer
    rw [keep _ (by omega), backed.2 i hi]
  | repeated rle byte =>
    exact .repeated (flat rle) ((keep _ (by have := rle.buffer; omega)).trans byte)
  | coded h =>
    have cursors := h.cursors.advance (after := after) 0 (Nat.zero_le _)
      (fun p hp => keep p hp.2.2) (fun p _ _ => keep p (by omega))
    exact .coded { h with
      table := h.table.same h.layout (fun p hp => keep p hp.2.2)
      cursors := by simpa using cursors
      mode := (record (by omega) (by omega)).trans h.mode
      count := (record (by omega) (by omega)).trans h.count
      index := (record (by omega) (by omega)).trans h.index
      width := (record (by omega) (by omega)).trans h.width
      balance := (record (by omega) (by omega)).trans h.balance }

/-- A match may overwrite any page slots, its stack and the output record.
All unconsumed literal bytes and cursors remain available for the next call. -/
theorem Loaded.after_match (loaded : Loaded m sp out lit base cap header left ss)
    (safe : StableSpan sp out lit 92) (apart : lit+92 ≤ base ∨ base+cap ≤ lit)
    (keep : ∀ p, (p < sp ∨ sp+112 ≤ p) → (p < out ∨ out+184 ≤ p) →
      (p < base ∨ base+cap ≤ p) → after p = m p) :
    Loaded after sp out lit base cap header left ss := by
  let updated : RAM := fun p => if p < base ∨ base+cap ≤ p then m p else after p
  have changed := buffer_only (after := updated) loaded apart (fun _ outside => if_pos outside)
  apply changed.same safe
  intro p stack record
  unfold updated
  split
  next outside => exact keep p stack record outside
  next => rfl

end RegScript.RVEmitLiterals
