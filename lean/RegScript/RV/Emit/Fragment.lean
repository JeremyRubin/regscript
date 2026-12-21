import RegScript.RV.Emit.Copy
import RegScript.RV.Emit.Delivery
import RegScript.RV.Emit.Page
import RegScript.RV.Emit.PieceMemory

namespace RegScript.RVEmitLiterals
open RV64 RVSlot Zstd
open RVCopyLiterals (Host)
open RVPagedMatch (Visit pageData)

set_option maxHeartbeats 950000
set_option maxRecDepth 16384

/-- One nonempty piece, from lookup to the loop latch or the error
epilogue. Charge at most one memory transfer and one page callback.
The callback snapshot precedes any possible reuse of its slot. -/
theorem drive_fragment {r s : Registers} {m initial : RAM} {host : Host} {visit : Visitor}
    {visitor ctx last sp out lit base start pending left fuel resumeFuel calls : Nat}
    {body physical h} {old : ByteArray} {ss : List LiteralSource.Segment}
    (ok : admit body physical = some h) (valid : Valid host visit (r 1) visitor)
    (layout : Paging h sp out lit base start)
    (state : PageState h sp out lit base start (r 10) visitor ctx last left initial old ss m)
    (loop : Loop r sp out lit pending s) (more : 0 < pending) (enough : pending ≤ left)
    (small : left < 2^31) (fits : old.size+pending ≤ h.size)
    (time : 67+174*min pending (2048-old.size%2048) ≤ fuel)
    (reserve : 25 ≤ resumeFuel) (budget : 2 ≤ calls) :
    let n := min pending (2048-old.size%2048)
    let run := service host visit (r 1) visitor resumeFuel calls ((execute rv code fuel 41 s).drive m)
    ∃ t k j after, min (resumeFuel-25) (fuel-(67+174*n)) ≤ k ∧ calls-2 ≤ j ∧
      Loop r sp out lit pending t ∧ t 20 = n ∧
      Unchanged out lit base (min h.size 131072) m after ∧
      match LiteralSource.copy old n ss with
      | none => readLE after 4 (out+8) = old.size ∧
        run = service host visit (r 1) visitor resumeFuel j ((execute rv code k 347 t).drive after)
      | some (output, rest) =>
        output.size = old.size+n ∧ (∀ i < old.size, memory output.data i = memory old.data i) ∧
        PageState h sp out lit base start (r 10) visitor ctx last (left-n) initial output rest after ∧
        run = (service host visit (r 1) visitor resumeFuel j ((execute rv code k 39 t).drive after)).map
          (prepend (if Visit visitor (old.size+n) h.size then
            [pageData ctx h.size (memory output.data) (old.size/2048)] else [])) := by
  intro n run
  have pos : 0 < n := by unfold n; omega
  have bounded : n ≤ pending := Nat.min_le_left ..
  have inside : old.size%2048+n ≤ 2048 := by unfold n; omega
  have within : old.size+n ≤ h.size := by omega
  have record := layout.record
  have backing := layout.backing
  rw [show (schedule h).size = h.tape.length by simp [schedule, ByteArray.size]] at backing
  obtain ⟨f, u, spare, begin', ready, low, page, piece, updated⟩ :=
    drive_piece (fuel-33) ok (by omega : old.size < h.size) (by omega) layout.room backing
      state.init loop (by omega)
  rw [show fuel-33+33 = fuel by omega] at begin'
  have input := state.input.same (after := applyStores
    (RVDestination.events (schedule h) out base start old.size) m) layout.stable
      (fun p _ _ => updated.outside p (by omega))
  obtain ⟨lo, hi⟩ := fragment_bounds (schedule h) base within inside
  have location : RVDestination.address (schedule h) base old.size =
      base + pageSlot wordRead (schedule h) (old.size/2048)*2048 + old.size%2048 := by
    rw [RVDestination.address, Physical.address, Nat.add_assoc]
  rw [location] at lo hi
  obtain ⟨v, g, c, a, ge, available, copying, length, copy, kept, success⟩ :=
    copy_piece (fuel := f) (resumeFuel := resumeFuel) (calls := calls) old input valid ready
      piece page low pos (by omega) small layout.literals layout.room layout.apart lo hi
      (by omega) (by omega) (by omega)
  rw [← location] at kept success
  unfold run
  rw [begin', copy]
  cases result : LiteralSource.copy old n ss with
  | none =>
    refine ⟨v, g, c, a, by omega, by omega, copying, length,
      fragment_unchanged updated within inside kept, ?_, rfl⟩
    refine Eq.trans (read_same _ _ ?_) state.init.position
    have := layout.buffer.2
    have recordAway := layout.stable.2
    rw [← location] at lo hi
    intro p _ _
    exact (kept p (by omega) (by omega)).trans (updated.outside p (by omega))
  | some pair =>
    obtain ⟨output, rest⟩ := pair
    obtain ⟨written, loaded⟩ := success output rest result
    obtain ⟨cursor, current, fields, unchanged, next⟩ :=
      state.advance layout updated written loaded pos inside within (prefix_bounds ok).2.1 kept
    obtain ⟨t, k, j, time', calls', carry, count, advance⟩ :=
      drive_advance (runFuel := g) (calls := c) resumeFuel copying length valid (by omega)
        within (prefix_bounds ok).2.1 cursor fields.pointer (fun _ => fields.sizeField)
        current fields.arg (by omega) (by omega)
    refine ⟨t, k, j, _, by omega, by omega, carry, count, unchanged,
      written.size, prior_bytes written, next, ?_⟩
    rw [next.history.delivery (ctx := ctx) (visitor := visitor) written.size pos within inside] at advance
    exact advance

end RegScript.RVEmitLiterals
