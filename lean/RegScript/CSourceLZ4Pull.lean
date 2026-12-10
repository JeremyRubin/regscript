import RegScript.CSourceLZ4
import RegScript.LZ4Incremental
import RegScript.LZ4Snapshots

namespace RegScript.CSource.LZ4

open LZ4Window
open LZ4Block (Bytes copyMatch copyMatch_length)
open LZ4Block.Incremental (Phase advance stage iteration Pulls finish stage_valid stage_growth)

private abbrev Logical := LZ4Block.Incremental.State

theorem copy_match_source :
    cLZ4Function! "copy_match" = r#"static void copy_match(RsLz4Decoder *d, uint32_t dst, uint32_t count) {
    uint8_t *history = d->history;
    uint32_t src = regscript_lz4_ring_index(d->produced - d->distance, d->capacity);
    if (d->distance == 1) {
        memset(history + dst, history[src], count);
        return;
    }
    while (count)
        {
            uint32_t piece = regscript_lz4_match_piece(src, count, d->distance, d->capacity);
            memmove(history + dst, history + src, piece);
            dst += piece;
            src = regscript_lz4_ring_index(src + piece, d->capacity);
            count -= piece;
        }
}"# := rfl

theorem pull_source_eq : pullSource =
    r#"_Bool rs_lz4_pull(RsLz4Decoder *d, uint32_t limit, RsSpan *output) {
    if (!d || !output || !limit || d->phase == RS_LZ4_BAD)
        return 0;
    const uint32_t start = regscript_lz4_ring_index(d->produced, d->capacity);
    const uint32_t target = d->produced + regscript_lz4_span_length(start, limit, d->capacity);
    uint32_t write = start;
    while (d->phase != RS_LZ4_DONE)
        {
            if (d->phase == RS_LZ4_TOKEN && !begin_literals(d))
                goto invalid;
            const uint32_t count = regscript_lz4_span_length(d->produced, d->pending, target);
            if (count) {
                if (d->phase == RS_LZ4_LITERAL) {
                    memcpy(d->history + write, d->input.data + d->cursor, count);
                    d->cursor += count;
                } else {
                    copy_match(d, write, count);
                }
                d->produced += count;
                d->pending -= count;
                write += count;
            }
            if (d->pending)
                break;
            if (d->phase == RS_LZ4_LITERAL) {
                if (!after_literals(d))
                    goto invalid;
            } else {
                d->phase = RS_LZ4_TOKEN;
            }
            if (d->produced == target)
                break;
        }
    *output = (RsSpan){d->history + start, write - start};
    return 1;
  invalid:
    d->phase = RS_LZ4_BAD;
    return 0;
}"# := rfl

private theorem capacity_bound {capacity : UInt32}
    (power : capacity.toNat.isPowerOfTwo) : capacity.toNat ≤ 2^31 := by
  obtain ⟨shift, h⟩ := power
  have less := capacity.toNat_lt
  have bound : shift ≤ 31 := by
    by_cases small : shift ≤ 31
    · exact small
    · have tooLarge : 2^32 ≤ (2 : Nat)^shift := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  rw [h]
  exact Nat.pow_le_pow_right (by decide) bound

/-- The pull target uses exact arithmetic even for the largest admitted
history buffer. It bounds both the requested output and its contiguous span. -/
theorem pull_geometry (produced capacity limit : UInt32)
    (power : capacity.toNat.isPowerOfTwo) (block : produced.toNat ≤ 4000000)
    (positive : 0 < limit.toNat) :
    let start := ringIndex produced capacity
    let span := spanLength start limit capacity
    let target := produced + span
    start.toNat = produced.toNat % capacity.toNat ∧
      start.toNat < capacity.toNat ∧ 0 < span.toNat ∧
      span.toNat ≤ limit.toNat ∧ start.toNat + span.toNat ≤ capacity.toNat ∧
      target.toNat = produced.toNat + span.toNat := by
  obtain ⟨shift, h⟩ := power
  have atStart := ringIndex_exact produced capacity h
  have fit := Nat.mod_lt produced.toNat (show 0 < capacity.toNat by rw [h]; exact Nat.two_pow_pos _)
  rw [← atStart] at fit
  have inside : ringIndex produced capacity ≤ capacity := UInt32.le_iff_toNat_le.mpr (by omega)
  have exactSpan := spanLength_exact (ringIndex produced capacity) limit capacity inside
  have bound := pullTarget_noOverflow produced (ringIndex produced capacity) limit capacity
    inside block (capacity_bound ⟨shift, h⟩)
  refine ⟨atStart, fit, by omega, by omega, by omega, ?_⟩
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt bound]

/-- Once the cursor is at or before the target, a C copy does exactly
the minimum of the pending length and the remaining space. -/
theorem pull_count (produced pending target : UInt32) (before : produced ≤ target) :
    (spanLength produced pending target).toNat =
      min (target.toNat - produced.toNat) pending.toNat := by
  rw [spanLength_exact _ _ _ before, Nat.min_comm]

/-- Bounds for all three uint32_t updates before the next iteration.
Input cursor advancement is separately limited by the literal's suffix. -/
theorem copy_fields (produced pending write count target capacity : UInt32)
    (inPending : count.toNat ≤ pending.toNat)
    (inTarget : produced.toNat + count.toNat ≤ target.toNat)
    (inBuffer : write.toNat + count.toNat ≤ capacity.toNat) :
    (produced + count).toNat = produced.toNat + count.toNat ∧
      (pending - count).toNat = pending.toNat - count.toNat ∧
      (write + count).toNat = write.toNat + count.toNat := by
  have endBound := target.toNat_lt
  have capacityBound := capacity.toNat_lt
  have sub := UInt32.le_iff_toNat_le.mpr inPending
  exact ⟨by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)],
    UInt32.toNat_sub_of_le _ _ sub,
    by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]⟩

/-- At a token, the equality guard is exactly exhaustion of the
remaining sequence allowance. Incrementing a funded counter is exact. -/
theorem sequence_debit (used limit : UInt32) (within : used ≤ limit) :
    (used = limit ↔ (limit - used).toNat = 0) ∧
      (used ≠ limit → (used + 1).toNat = used.toNat + 1 ∧
        (limit - (used + 1)).toNat = (limit - used).toNat - 1) := by
  have left := UInt32.toNat_sub_of_le _ _ within
  have le := UInt32.le_iff_toNat_le.mp within
  constructor
  · rw [← UInt32.toNat_inj, left]
    omega
  · intro active
    have lt : used.toNat < limit.toNat := by
      have diseq : used.toNat ≠ limit.toNat := fun h => active (UInt32.toNat_inj.mp h)
      omega
    have bound := limit.toNat_lt
    have next : (used + 1).toNat = used.toNat + 1 := by
      rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have live : used + 1 ≤ limit := UInt32.le_iff_toNat_le.mpr (by omega)
    exact ⟨next, by rw [UInt32.toNat_sub_of_le _ _ live, left, next]; omega⟩

/-- The returned span is contiguous and lies within the part of history
written during this pull. It can be read before the next pull overwrites it. -/
theorem borrow_output {cap start : Nat} {s t : Logical} {memory : Ring.Memory}
    (startIndex : start = s.history.length % cap)
    (grew : s.history.length ≤ t.history.length)
    (contiguous : start + (t.history.length - s.history.length) ≤ cap)
    (live : Ring.Represents cap t.history.reverse memory)
    (j : Nat) (inside : j < t.history.length - s.history.length) :
    memory (start + j) = t.history.reverse[s.history.length + j]? := by
  rw [startIndex, ← Ring.contiguous (by omega : s.history.length % cap + j < cap)]
  exact live _ (by simpa only [List.length_reverse] using (show s.history.length + j < t.history.length by omega))
    (by simp only [List.length_reverse]; omega)

/-- Effects of the three C copy paths on backed, disjoint input and
history objects. The byte lists and memory function are the contents of
those objects, while the current output prefix is a ghost observation. -/
inductive Copies (capacity : Nat) (s : Logical) (memory : Ring.Memory) :
    Nat → Bytes → Ring.Memory → Prop where
  | skip : Copies capacity s memory 0 s.history memory
  | literal {count total code : Nat} {first : Bool} (n : Nat)
      (phase : s.phase = .literals count total code first)
      (inputRoom : n ≤ s.source.length)
      (dstRoom : s.history.length % capacity + n ≤ capacity) :
      Copies capacity s memory n ((s.source.take n).reverse ++ s.history)
        (Ring.write (s.history.length % capacity) (s.source.take n) memory)
  | fill {count : Nat} {byte : UInt8} {tail : Bytes} (n : Nat)
      (phase : s.phase = .match count 1) (history : s.history = byte :: tail)
      (read : memory ((s.history.length - 1) % capacity) = some byte)
      (dstRoom : s.history.length % capacity + n ≤ capacity) :
      Copies capacity s memory n (List.replicate n byte ++ byte :: tail)
        (Ring.write (s.history.length % capacity) (List.replicate n byte) memory)
  | match {count distance n : Nat} {out : Bytes} {next : Ring.Memory}
      (phase : s.phase = .match count distance) (general : distance ≠ 1)
      (dstRoom : s.history.length % capacity + n ≤ capacity)
      (steps : Ring.Moves capacity distance n s.history memory out next) :
      Copies capacity s memory n out next

private theorem copyExists (capacity n : Nat) (s : Logical) (memory : Ring.Memory)
    (live : Ring.Represents capacity s.history.reverse memory)
    (supported : 16384 ≤ capacity) (fit : s.history.length % capacity + n ≤ capacity)
    (pending : n ≤ s.phase.pending) (size : Nat) (valid : s.Valid size) :
    ∃ output next, Copies capacity s memory n output next ∧
      Ring.Represents capacity output.reverse next ∧
      (match s.phase with
       | .match _ distance => copyMatch distance n s.history = some output
       | _ => output = (s.source.take n).reverse ++ s.history) := by
  by_cases empty : n = 0
  · subst n
    exact ⟨_, _, .skip, live, by cases h : s.phase <;> simp [copyMatch]⟩
  · cases phase : s.phase with
    | done | token =>
      simp [phase, Phase.pending] at pending
      contradiction
    | literals count total code first =>
      have inputRoom : n ≤ s.source.length := by
        simp [phase, Phase.pending] at pending
        simp [LZ4Block.Incremental.State.Valid, phase] at valid
        omega
      refine ⟨_, _, .literal n phase inputRoom fit, ?_, rfl⟩
      rw [List.reverse_append, List.reverse_reverse]
      simpa using Ring.write_represents (bytes := s.source.take n) live
        (by simpa [Nat.min_eq_left inputRoom] using fit)
    | «match» count distance =>
      have bounds : count ≤ s.room ∧ 0 < distance ∧ distance ≤ 16384 ∧ distance ≤ s.history.length := by
        simpa [phase] using valid.2
      have dist := bounds.2
      by_cases unit : distance = 1
      · subst distance
        cases history : s.history with
        | nil => rw [history] at dist; simp at dist
        | cons byte tail =>
          rw [history] at live fit
          obtain ⟨read, copied, keep⟩ := Ring.fill_piece live (by omega) fit
          refine ⟨_, _, .fill n phase history (by simpa [history] using read)
            (by simpa [history] using fit), ?_, by simpa [phase, history] using copied⟩
          simpa [history] using keep
      · obtain ⟨output, next, trace, keep⟩ := Ring.move_loop capacity distance n s.history
          memory live dist.1 dist.2.2 (by omega) fit
        exact ⟨output, next, .match phase unit fit trace, keep, by simpa [phase] using trace.copy_eq⟩

private theorem copyStage (capacity space : Nat) (s : Logical) (memory : Ring.Memory)
    (live : Ring.Represents capacity s.history.reverse memory)
    (supported : 16384 ≤ capacity) (fit : s.history.length % capacity + space ≤ capacity)
    (size : Nat) (valid : s.Valid size) :
    ∃ t next, stage (s.phase.pending > 0) space s = some t ∧
      Copies capacity s memory (min space s.phase.pending) t.history next ∧
      Ring.Represents capacity t.history.reverse next := by
  let n := min space s.phase.pending
  have fit' : s.history.length % capacity + n ≤ capacity :=
    Nat.le_trans (Nat.add_le_add_left (Nat.min_le_left _ _) _) fit
  obtain ⟨bytes, next, trace, keep, eq⟩ :=
    copyExists capacity n s memory live supported fit' (Nat.min_le_right _ _) size valid
  cases phase : s.phase with
  | done | token =>
    exact ⟨s, memory, by simp [stage, Phase.pending],
      by simpa [phase, Phase.pending] using Copies.skip (capacity := capacity) (s := s) (memory := memory),
      live⟩
  | literals pending total code first =>
    cases pending with
    | zero =>
      exact ⟨s, memory, by simp [stage, Phase.pending],
        by simpa [phase, Phase.pending] using Copies.skip (capacity := capacity) (s := s) (memory := memory),
        live⟩
    | succ pending =>
      have nEq : n = min space (pending + 1) := by simp [n, phase, Phase.pending]
      have bytesEq : bytes = (s.source.take n).reverse ++ s.history := by simpa [phase] using eq
      let t : Logical := ⟨s.source.drop n, s.room - n, bytes, s.fuel,
        .literals (pending + 1 - n) total code first⟩
      refine ⟨t, next, ?_, by simpa only [t, nEq, Phase.pending] using trace, keep⟩
      simp [phase, advance, stage, Phase.pending, t, bytesEq, nEq]
  | «match» pending distance =>
    cases pending with
    | zero =>
      exact ⟨s, memory, by simp [stage, Phase.pending],
        by simpa [phase, Phase.pending] using Copies.skip (capacity := capacity) (s := s) (memory := memory),
        live⟩
    | succ pending =>
      have copied : copyMatch distance (min space (pending + 1)) s.history = some bytes := by
        simpa [phase, n, Phase.pending] using eq
      have nEq : n = min space (pending + 1) := by simp [n, phase, Phase.pending]
      let t : Logical := ⟨s.source, s.room - n, bytes, s.fuel, .match (pending + 1 - n) distance⟩
      exact ⟨t, next, by simp [phase, advance, stage, Phase.pending, copied, Option.bind, t, nEq],
        by simpa only [t, nEq, Phase.pending] using trace, keep⟩

private theorem administrative_history {s t : Logical} {enabled : Bool}
    (ok : stage enabled 0 s = some t) : t.history = s.history := by
  cases enabled
  · cases ok; rfl
  cases phase : s.phase with
  | done =>
    simp [stage, advance, phase] at ok
    subst t
    rfl
  | token first =>
    cases fuel : s.fuel with
    | zero => simp [stage, advance, phase, fuel] at ok
    | succ fuel =>
      cases header : LZ4Block.openLiterals s.source s.room with
      | none => simp [stage, advance, phase, fuel, header, Option.bind] at ok
      | some l =>
        simp [stage, advance, phase, fuel, header, Option.bind] at ok
        subst t
        rfl
  | literals n total code first =>
    cases n with
    | zero =>
      cases header : LZ4Block.closeLiterals s.source s.room s.history.length total code first with
      | none => simp [stage, advance, phase, header, Option.bind] at ok
      | some l =>
        cases l <;> simp [stage, advance, phase, header, Option.bind] at ok <;> subst t <;> rfl
    | succ n =>
      simp [stage, advance, phase] at ok
      subst t
      rfl
  | «match» n distance =>
    cases n <;> simp [stage, advance, phase, copyMatch, Option.bind] at ok <;> subst t <;> rfl

/-- A source loop iteration has only two rejecting parser calls. If the
first succeeds, all copies are defined before trying the second. -/
inductive Iterates (cap space : Nat) (s : Logical) (memory : Ring.Memory) :
    Option Logical → Ring.Memory → Prop where
  | badToken (rejected : stage s.phase.isToken 0 s = none) :
      Iterates cap space s memory none memory
  | copy {p q : Logical} {out : Option Logical} {next : Ring.Memory}
      (pre : stage s.phase.isToken 0 s = some p)
      (ran : stage (p.phase.pending > 0) space p = some q)
      (writes : Copies cap p memory (min space p.phase.pending) q.history next)
      (after : stage q.phase.canClose 0 q = out) :
      Iterates cap space s memory out next

theorem iteration_realized {cap space size : Nat} {s : Logical} {memory : Ring.Memory}
    (valid : s.Valid size) (live : Ring.Represents cap s.history.reverse memory)
    (supported : 16384 ≤ cap) (fit : s.history.length % cap + space ≤ cap) :
    ∃ next, Iterates cap space s memory (iteration space s) next ∧
      ∀ t, iteration space s = some t → Ring.Represents cap t.history.reverse next := by
  cases pre : stage s.phase.isToken 0 s with
  | none =>
    rw [show iteration space s = none by simp [iteration, pre]]
    exact ⟨_, .badToken pre, by simp⟩
  | some p =>
    have same := administrative_history pre
    obtain ⟨q, next, copied, trace, keep⟩ :=
      copyStage cap space p memory (by simpa [same] using live) supported
        (by simpa [same] using fit) size (stage_valid valid pre)
    have result : iteration space s = stage q.phase.canClose 0 q := by
      simp [iteration, pre, copied]
    refine ⟨next, result ▸ .copy pre copied trace rfl, fun t ok => ?_⟩
    rw [result] at ok
    simpa [← administrative_history ok] using keep

/-- Finite operational trace of the source loop. The only unsuccessful
return marks the decoder bad. Successful returns expose a borrowed view
of the final memory as specified by `borrow_output`. -/
inductive Calls (cap target : Nat) : Logical → Ring.Memory → Option (Logical × Ring.Memory) → Prop where
  | stop {s : Logical} {memory : Ring.Memory}
      (finished : s.phase = .done ∨ target ≤ s.history.length) :
      Calls cap target s memory (some (s, memory))
  | reject {s : Logical} {memory next : Ring.Memory}
      (active : s.phase ≠ .done) (room : s.history.length < target)
      (ran : Iterates cap (target - s.history.length) s memory none next) :
      Calls cap target s memory none
  | more {s t : Logical} {memory next : Ring.Memory} {out : Option (Logical × Ring.Memory)}
      (active : s.phase ≠ .done) (room : s.history.length < target)
      (ran : Iterates cap (target - s.history.length) s memory (some t) next)
      (rest : Calls cap target t next out) :
      Calls cap target s memory out

theorem Iterates.eq_iteration {cap space : Nat} {s : Logical} {memory next : Ring.Memory}
    {out : Option Logical} (ran : Iterates cap space s memory out next) :
    iteration space s = out := by
  cases ran with
  | badToken pre => simp [iteration, pre]
  | copy pre copied _ after => simp [iteration, pre, copied, after]

theorem Calls.projects {cap target : Nat} {s : Logical} {memory : Ring.Memory}
    {out : Option (Logical × Ring.Memory)} (ran : Calls cap target s memory out) :
    Pulls target s (out.map Prod.fst) := by
  induction ran with
  | stop finished => exact .stop finished
  | reject active room ran => exact .reject active room ran.eq_iteration
  | more active room ran _ ih => exact .more active room ran.eq_iteration ih

private theorem spanFits {cap target : Nat} {before after : Logical}
    (positive : 0 < cap)
    (grew : before.history.length ≤ after.history.length)
    (fit : before.history.length % cap + (target - before.history.length) ≤ cap)
    (within : after.history.length ≤ target) :
    after.history.length % cap + (target - after.history.length) ≤ cap := by
  by_cases atTarget : target = after.history.length
  · simp [atTarget, Nat.le_of_lt (Nat.mod_lt _ positive)]
  · have address : after.history.length % cap =
        before.history.length % cap + (after.history.length - before.history.length) := by
      have eq : before.history.length + (after.history.length - before.history.length) =
          after.history.length := by omega
      conv => lhs; rw [← eq]
      exact Ring.contiguous (by omega)
    omega

theorem pull_realized {cap target size : Nat} {s : Logical} {out : Option Logical}
    (run : Pulls target s out) (valid : s.Valid size)
    (supported : 16384 ≤ cap) (memory : Ring.Memory)
    (live : Ring.Represents cap s.history.reverse memory)
    (fit : s.history.length % cap + (target - s.history.length) ≤ cap) :
    ∃ result, Calls cap target s memory result ∧ result.map Prod.fst = out ∧
      ∀ t next, result = some (t, next) → Ring.Represents cap t.history.reverse next := by
  induction run generalizing memory with
  | stop finished =>
    exact ⟨some (_, _), .stop finished, rfl, fun _ _ eq => by cases eq; exact live⟩
  | reject active room failed =>
    obtain ⟨next, ran, _⟩ := iteration_realized valid live supported fit
    rw [failed] at ran
    exact ⟨none, .reject active room ran, rfl, by simp⟩
  | @more s t out active room advanced _ ih =>
    obtain ⟨next, ran, writes⟩ := iteration_realized valid live supported fit
    rw [advanced] at ran
    have grew := LZ4Block.Incremental.iteration_growth valid advanced
    have nextFit := spanFits (by omega) grew.1 fit (by omega)
    obtain ⟨result, rest, projected, keep⟩ :=
      ih (LZ4Block.Incremental.iteration_valid valid advanced) next (writes t advanced) nextFit
    exact ⟨result, .more active room ran rest, projected, keep⟩

end RegScript.CSource.LZ4
