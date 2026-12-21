import RegScript.RV.Emit.State
import RegScript.RV.Match.Range

namespace RegScript.RVEmitLiterals
open RV64 RVSlot Zstd
open RVCopyLiterals (Appended)
open RVDestination (address post)

set_option maxHeartbeats 600000

variable {h : Prefix} {sp out lit base start header visitor ctx last left n : Nat}
    {initial m installed after : RAM} {old output : ByteArray} {ss rest : List LiteralSource.Segment}

theorem fragment_bounds (tape : ByteArray) (base : Nat) {pos size n : Nat}
    (within : pos+n ≤ size) (inside : pos%2048+n ≤ 2048) :
    base ≤ address tape base pos ∧ address tape base pos+n ≤ base+min size 131072 := by
  have := RVPagedMatch.in_buffer tape within inside
  unfold RVDestination.address
  omega

/-- Include both the slot owner stores and the subsequent literal
stores. These bounds hold even when a Huffman stream is rejected. -/
theorem fragment_unchanged {pos size : Nat} {tape : ByteArray}
    (updated : post m installed tape out base pos)
    (within : pos+n ≤ size) (inside : pos%2048+n ≤ 2048)
    (kept : ∀ p, (p < address tape base pos ∨ address tape base pos+n ≤ p) →
      (p < lit ∨ lit+92 ≤ p) → after p = installed p) :
    Unchanged out lit base (min size 131072) m after := by
  obtain ⟨lo, hi⟩ := fragment_bounds tape base within inside
  intro p record source data
  exact (kept p (by omega) source).trans (updated.outside p (by omega))

/-- An accepted fragment advances the position but leaves the completed
page installed until the next lookup. The fields before the position
store are exactly the ones loaded by the RV64 advance sequence. -/
theorem PageState.advance (layout : Paging h sp out lit base start)
    (state : PageState h sp out lit base start header visitor ctx last left initial old ss m)
    (updated : post m installed (schedule h) out base old.size)
    (written : Appended old output after (address (schedule h) base old.size) n)
    (loaded : Loaded after sp out lit base (min h.size 131072) header (left-n) rest)
    (positive : 0 < n) (inside : old.size%2048+n ≤ 2048)
    (within : old.size+n ≤ h.size) (small : h.size ≤ 4000000)
    (kept : ∀ p, (p < address (schedule h) base old.size ∨ address (schedule h) base old.size+n ≤ p) →
      (p < lit ∨ lit+92 ≤ p) → after p = installed p) :
    let next := storeLE after 4 (out+8) (old.size+n)
    readLE after 4 (out+8) = old.size ∧
      readLE after 8 (out+152) = base + pageSlot wordRead (schedule h) (old.size/2048)*2048 ∧
      OutputFields after out h.size visitor ctx last ∧
      Unchanged out lit base (min h.size 131072) m next ∧
      PageState h sp out lit base start header visitor ctx last (left-n) initial output rest next := by
  intro next
  obtain ⟨lo, hi⟩ := fragment_bounds (schedule h) base within inside
  have record := layout.stable.2
  have data := layout.buffer.2
  have tape := layout.tape.2
  have unchanged := fragment_unchanged updated within inside kept
  obtain ⟨pos, current, fields, init, fields'⟩ :=
    output_step (n := n) state.init updated state.fields
      (fun p _ _ => kept p (by omega) (by omega))
      (fun p _ _ => kept p (by have := layout.tapeData; omega) (by have := layout.tapeLit; omega))
      (by omega) positive (by omega) (by omega)
  have advance (p : Nat) (away : p < out ∨ out+184 ≤ p) : next p = after p :=
    store_outside _ _ _ _ _ (by omega)
  refine ⟨pos, current, fields, unchanged.trans (fun p a _ _ => advance p a),
    ?_, fields', ?_, loaded.same layout.stable (fun p _ a => advance p a)⟩
  · rw [written.size]
    exact init
  · apply Buffer.same (mem := after) _ (fun i _ => advance _ (by omega))
    apply state.history.append written inside
    intro i bound outside
    have := layout.apart
    exact (kept _ outside (by omega)).trans (updated.outside _ (by omega))

end RegScript.RVEmitLiterals
