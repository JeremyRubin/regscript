import RegScript.RV.Match.Complete
import RegScript.RV.Match.Failure
import RegScript.RV.Match.Due
import RegScript.RV.Match.Map
import RegScript.RV.Match.EarlyMemory
import RegScript.ZstdReplayWire

namespace RegScript.RVPagedMatch
open RV64 RV64.FullFrame RVSlot Zstd
open ZstdMatch (pagePieces copyPieces)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- A short page is complete only at the declared end of output. -/
def reported (visitor size first stop : Nat) :=
  if visitor = 0 then [] else
    List.range' (first/2048) (stop/2048 +
      (if first < stop ∧ stop = size ∧ stop%2048 ≠ 0 then 1 else 0) - first/2048)

theorem reported_empty (visitor size pos : Nat) : reported visitor size pos pos = [] := by
  simp [reported]

private theorem reported_full (visitor size pos dist len : Nat) (space : pos+len ≤ size) :
    duePages visitor size pos (pagePieces pos dist len) = reported visitor size pos (pos+len) := by
  unfold reported
  split
  · subst visitor; exact duePages_zero ..
  · next enabled =>
    rw [duePages_eq enabled space]
    simp only [show (pos < pos+len) ↔ 0 < len by omega]

/-- The P2 block parser bounds length and output space. No valid
distance or live schedule is assumed here. The linked return agrees
with the wire operation. On success the output array can be used as
the logical prefix for the next match. On failure even the partial
effects on the cursor, buffer and completed visits are accounted for. -/
theorem drive_wire {r : Registers} {f out base start last visitor ctx : Nat}
    {body physical h} {mem initial : RAM} (input : Bytes) (watch : Nat → Prop)
    (ok : admit body physical = some h) (enough : input.size+r 12 ≤ h.size)
    (bounded : r 12 ≤ 16384)
    (layout : Layout r h f out base start last) (arg : r 10 = out)
    (init : RVDestination.Initial mem (schedule h) out base start input.size)
    (pointer : readLE mem 8 (out+176) = last)
    (observe : Observer mem out h.size visitor ctx)
    (buffer : ∀ i < min h.size 131072, mem (base+i) =
      Physical.replay (pageSlot wordRead (schedule h)) initial (memory input) input.size i) :
    let slot := pageSlot wordRead (schedule h)
    let kept := if Zstd.guarded (some slot) input (r 11) (r 12) then
        completed slot input.size (r 11) (pagePieces input.size (r 11) (r 12))
      else []
    let answer := wireCopy (some slot) input (r 11) (r 12)
    let stop := if answer.isSome then input.size+r 12 else input.size+kept.sum
    duePages visitor h.size input.size kept = reported visitor h.size input.size stop ∧
    Pieces h f out base start last visitor ctx (r 11) watch (fun tr m =>
      Returned r (if answer.isSome then 1 else 0) tr ∧ readLE m 4 (out+8) = stop ∧
      TableEffect h last input.size (r 11) (if answer.isSome then r 12 else kept.sum) mem m ∧
      match answer with
      | some output =>
        output.size = stop ∧ RVDestination.Initial m (schedule h) out base start stop ∧
        readLE m 8 (out+176) = last ∧ Observer m out h.size visitor ctx ∧
        Respects h f out base last watch mem m ∧
        ∀ i < min h.size 131072, m (base+i) =
          Physical.replay slot initial (memory output) output.size i
      | none =>
        let partialBytes := copyPieces ZstdCopy.copy (memory input) input.size (r 11) kept
        ∀ i < min h.size 131072, m (base+i) =
          Physical.replay slot initial partialBytes stop i)
      input.size (memory input) kept ((linked emitPagedMatchBytes 120 r).drive mem) := by
  let slot := pageSlot wordRead (schedule h)
  let parts := pagePieces input.size (r 11) (r 12)
  have cap := (prefix_bounds ok).2.1
  have outside := layout.frameAway
  dsimp only
  by_cases good : Zstd.guarded (some slot) input (r 11) (r 12)
  · rw [if_pos good]
    have positive := Nat.ne_of_gt good.1
    have valid := good.2.1
    have window := (good.2.2 rfl).1
    by_cases empty : r 12 = 0
    · have validZero := good
      rw [empty] at validZero
      have run := drive_empty layout arg rfl (by omega) positive window valid empty init
        pointer observe
      rw [empty, wire_empty _ _ _ validZero, pagePieces, dif_neg (by decide), completed,
        duePages, Pieces]
      refine ⟨(reported_empty ..).symm, run.1, run.2.2.1.position, ?_, rfl,
        run.2.2.1, run.2.2.2.1, run.2.2.2.2, ?_, ?_⟩
      · rw [run.2.1]
        exact .saved layout .empty
      · rw [run.2.1]
        exact .saved
      intro i hi
      rw [run.2.1, saves_outside _ _ _ _ (by omega)]
      exact buffer i hi
    by_cases live : checkPieces slot input.size (r 11) parts
    · obtain ⟨output, wire, size, replay⟩ := wire_replay slot initial input good live
      obtain ⟨_, _, run⟩ := drive_match watch ok enough positive window valid layout arg rfl empty
        init pointer observe buffer bounded live
      rw [completed_all live, wire]
      refine ⟨reported_full _ _ _ _ _ enough, run.map ?_⟩
      rintro t m ⟨success, updated, ptr, obs, table, safe, history⟩
      refine ⟨success, updated.position, table, size, updated, ptr, obs, safe, ?_⟩
      exact fun i hi => (history i hi).trans (replay i)
    · have run := drive_evicted watch ok enough positive window valid layout arg rfl empty
        init pointer observe buffer live
      have timing := due_completed (visitor := visitor) live enough
      rw [wire_failed slot input _ _ (.inr live)]
      refine ⟨?_, run.map ?_⟩
      · simp only [Option.isSome_none, Bool.false_eq_true, if_false]
        rw [timing.2, reported]
        have early := Nat.lt_of_lt_of_le timing.1 enough
        unfold slot at early
        simp only [slot, Nat.ne_of_lt early, false_and, and_false, if_false, Nat.add_zero]
      · rintro t m ⟨failure, cursor, _, _, table, history⟩
        exact ⟨failure, cursor, table, history⟩
  · have bad : r 11 = 0 ∨ 16384 < r 11 ∨ input.size < r 11 := by
      simp [Zstd.guarded] at good
      omega
    have run := drive_bad_distance layout arg rfl init.position bad
    rw [if_neg good, wire_failed slot input _ _ (.inl good), duePages, Pieces, List.sum_nil,
      Nat.add_zero, copyPieces]
    refine ⟨(reported_empty ..).symm, run.1, ?_, ?_, ?_⟩
    · rw [run.2]
      have output := layout.output
      exact (read_same _ _ fun p _ _ => saves_outside _ _ _ p (by omega)).trans init.position
    · rw [run.2]
      exact .saved layout .empty
    · intro i hi
      rw [run.2, saves_outside _ _ _ _ (by omega)]
      exact buffer i hi

end RegScript.RVPagedMatch
