import RegScript.RV.Emit.Memory
import RegScript.RV.Emit.Kind
import RegScript.RV.Emit.PagedStreams
import RegScript.RV.Emit.Entropy
import RegScript.RV.Emit.Flat

namespace RegScript.RVEmitLiterals
open RV64 Zstd
open FourHNative (copyBytes)
open RVCopyLiterals (Host Appended fill)

set_option maxRecDepth 16384
set_option maxHeartbeats 900000

/-- From the mode load to the advance or reject branch. A fragment
consumes at most one external call. The remaining source is safe for
the next lookup, regardless of which physical slot it selects. -/
theorem copy_piece {r s : Registers} {m : RAM} {host : Host} {visit : Visitor}
    {visitor sp out lit base cap pending ptr low left n fuel resumeFuel calls : Nat}
    {ss : List LiteralSource.Segment} (old : ByteArray)
    (loaded : Loaded m sp out lit base cap (r 10) left ss)
    (valid : Valid host visit (r 1) visitor) (loop : Loop r sp out lit pending s)
    (piece : s 20 = n) (page : s 11 = ptr) (offset : s 10 = low)
    (more : 0 < n) (enough : n ≤ left) (small : left < 2^31)
    (record : lit+92 ≤ 2^64) (room : base+cap ≤ 2^64)
    (apart : lit+92 ≤ base ∨ base+cap ≤ lit)
    (lo : base ≤ ptr+low) (hi : ptr+low+n ≤ base+cap)
    (time : 16+174*n ≤ fuel) (reserve : 7 ≤ resumeFuel) (budget : 1 ≤ calls) :
    let dst := ptr+low
    let spec := LiteralSource.copy old n ss
    ∃ t k j after, min (resumeFuel-7) (fuel-(16+174*n)) ≤ k ∧ calls-1 ≤ j ∧
      Loop r sp out lit pending t ∧ t 20 = n ∧
      service host visit (r 1) visitor resumeFuel calls ((execute rv code fuel 76 s).drive m) =
        service host visit (r 1) visitor resumeFuel j
          ((execute rv code k (if spec.isSome then 206 else 347) t).drive after) ∧
      (∀ p, (p < dst ∨ dst+n ≤ p) → (p < lit ∨ lit+92 ≤ p) → after p = m p) ∧
      ∀ output rest, spec = some (output, rest) →
        Appended old output after dst n ∧ Loaded after sp out lit base cap (r 10) (left-n) rest := by
  have dispatch {kind : Nat} := drive_kind (m := m) (kind := kind) (fuel-4) loop piece page offset (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 4 ≤ fuel)] at dispatch
  dsimp only
  cases loaded with
  | empty _ => omega
  | @plain src _ _ _ raw fits backed =>
    obtain ⟨u, start, ready, size, dest, _⟩ := dispatch raw.mode
    rw [if_pos rfl, if_pos rfl] at start
    have safe := raw.buffer
    obtain ⟨t, k, j, time', calls', keep, len, run⟩ :=
      service_raw (fuel := fuel-4+1) valid ready size dest enough small (by omega)
        (by omega) (src := src) (by omega) (by intro; omega) (by omega)
        raw.pointer raw.count (by omega) reserve budget
    obtain ⟨output, rest, model, written, next⟩ :=
      flat_plain (r 10) old raw fits backed enough small lo hi apart
    rw [model]
    refine ⟨t, k, j,
      storeLE (storeLE (copyBytes m src (ptr+low) n) 8 lit (src+n)) 4 (lit+12) (left-n),
      by omega, calls', keep, len, ?_, ?_, ?_⟩
    · rw [start]
      exact run
    · intro p _ _
      rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
        copyBytes, if_neg (by omega)]
    · intro o l eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      exact ⟨written, next⟩
  | @repeated src _ _ rle byte =>
    obtain ⟨u, start, ready, size, dest, _⟩ := dispatch rle.mode
    rw [if_neg (by decide : 1 ≠ 0), if_neg (by decide : 1 ≠ 0), if_pos rfl] at start
    obtain ⟨t, keep, len, run⟩ :=
      service_repeat (fuel := fuel-4) (resumeFuel := resumeFuel) valid ready size dest
        enough small (by omega) (by omega) (by omega) rle.pointer rle.count
        (by omega) (by omega) budget
    obtain ⟨output, rest, model, written, next⟩ :=
      flat_repeated (r 10) old rle byte enough small lo hi apart
    rw [model]
    refine ⟨t, resumeFuel-4, calls-1,
      storeLE (fill m src (ptr+low) n) 4 (lit+12) (left-n),
      by omega, Nat.le_refl _, keep, len, ?_, ?_, ?_⟩
    · rw [start]
      exact run
    · intro p _ _
      rw [store_outside _ _ _ _ _ (by omega), fill, if_neg (by omega)]
    · intro o l eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      exact ⟨written, next⟩
  | @coded _ _ _ _ _ kind _ _ input =>
    obtain ⟨u, start, ready, size, dest, _⟩ := dispatch input.mode
    have := input.compressed
    simp only [if_neg (show kind ≠ 0 by omega), if_neg (show kind ≠ 1 by omega)] at start
    obtain ⟨layout, cursors⟩ := input.take lo hi
    obtain ⟨j, t, after, ge, keep, len, run, kept, result⟩ :=
      drive_paged_streams (k := fuel-(16+174*n)) (fuel := fuel-4) old ready size dest layout
        input.table cursors more enough small input.small input.width input.balance input.index
        input.count (by omega)
    refine ⟨t, j, calls, after, by omega, by omega, keep, len, ?_, ?_, ?_⟩
    · rw [start, run]
    · exact fun p h _ => kept p h (by omega)
    · intro output rest ok
      obtain ⟨count, written, suffix⟩ := result output rest ok
      exact ⟨written, input.next lo hi kept count suffix⟩

end RegScript.RVEmitLiterals
