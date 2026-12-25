import BatchOrder

/-! Re-enter the ID reader without a second prologue. The continuation
uses the same program allocation and the saved caller's frame. -/
namespace RegScript.RV64.SailProof.Batch

open CSource BatchId

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Count (domain : Nat → Prop) (v : Registers) (d count : Nat) (m : RAM) : Prop where
  field : Field domain v 4 (d+1544)
  small : count ≤ 255
  size : readLE m 4 (d+1544) = count

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {l : Site}
  {v w : Registers} {pc d p count fuel : Nat} {m a : RAM} {bs memory : Bytes}
  {r : Reader} {more : Bool}

theorem Count.keep (h : Count domain v d count m)
    (same : ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i) :
    Count domain v d count a :=
  { h with size := (h.field.read same).trans h.size }

theorem Operands.resume (input : Operands domain v d p r.len m bs)
    (state : Active domain v pc d w m) (flag : w 20 &&& 1 = more.toNat)
    (stack : Mapped domain 176 (base v)) (dir : Count domain v d count m)
    (live : r.Live memory (2^64-1)) (suffix : bs <:+ r.unread memory) :
    Frame domain w v m pc ∧ ∃ next, next.len = r.len ∧ next.unread memory = bs ∧
      Input domain w m memory next p count more := by
  obtain ⟨prior, wire⟩ := suffix
  have length := Reader.unread_length live
  rw [← wire, List.length_append] at length
  have fits : prior.length ≤ r.len-r.pos := by omega
  have read : (r.skip prior.length).unread memory = bs := by
    rw [Reader.unread_skip, ← wire, List.drop_left]
  have top := state.frame.top
  rw [state.sp] at top
  have := state.frame.room
  have := input.sep.reader
  refine ⟨⟨state.frame, ?_⟩, r.skip prior.length, rfl, read,
    Reader.skip_live live fits, ?_, ?_, fun _ => input.program, ?_, ?_, ?_, flag, ?_⟩
  · rw [state.reader, state.sp]; omega
  · rw [read, state.reader]; exact input.reader
  · rw [state.reader]; exact input.header
  · rw [state.sp]; omega
  · rw [state.sp]; exact fun i lo hi => stack i (by omega) (by omega)
  · rw [state.sp, state.reader]; omega
  · intro next b loaded ordinary
    rw [state.sp, state.reader, state.pool]
    have := dir.field.stack
    exact ⟨⟨dir.field.fits, dir.small, dir.size, dir.field.mapped⟩, dir.field.cursor, by omega⟩

def Next (text : List Nat) (domain : Nat → Prop) (s : Cpu) (l : Site)
    (v : Registers) (pc d fuel : Nat) (a : RAM) (choice : Decision) : Prop :=
  match choice with
  | .routine id => ∃ u, Active domain v pc d u a ∧ u 10 = id.toNat ∧
      Link.AtPC text domain s (fuel+28) (l.start+14) u a
  | .invalid | .complete => ∃ u, Preserved v u ∧ u 10 = result choice ∧
      Link.AtPC text domain s (fuel+43) pc u a

theorem Active.next (state : Active domain v pc d w m)
    (hit : Link.AtPC text domain s fuel l.start w m)
    (leaf : Link.Leaf text l.reader rsByteBytes) (layout : Layout (loadLinked text 0) l)
    (pop : Pop (loadLinked text 0) l) (flag : w 20 &&& 1 = more.toNat)
    (stack : Mapped domain 176 (base v)) (dir : Count domain v d count m)
    (input : Operands domain v d p r.len m bs)
    (live : r.Live memory (2^64-1)) (suffix : bs <:+ r.unread memory) :
    ∃ a, Next text domain s l v pc d fuel a (onWire more count bs) ∧
      Operands domain v d p r.len a (bs.drop 1) ∧
      (bs = [] → a = m) ∧
      ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i := by
  obtain ⟨frame, next, len, wire, arg⟩ := input.resume state flag stack dir live suffix
  obtain ⟨cpu, steps, entry, mapped⟩ := hit
  obtain ⟨a, result, pos, eof, _, same⟩ := dispatchId leaf layout pop entry mapped arg frame
  have size := Reader.unread_length arg.live
  rw [wire, len] at size
  rw [wire] at result pos eof
  rw [state.reader] at pos same
  rw [state.sp] at same
  have top := state.frame.top
  rw [state.sp] at top
  have := input.sep.reader
  refine ⟨a, ?_, ?_, eof, fun i sp rd => same i rd (by omega)⟩
  · cases choice : onWire more count bs with
    | routine id =>
      rw [choice] at result
      obtain ⟨_, u, keep, code, status, t, rest, done⟩ := result
      refine ⟨u, (state.move (keep.fixed (status.trans state.success.symm))).store ?_, code, t, steps.append rest, done⟩
      intro i inside
      exact same i (by omega) (by omega)
    | invalid | complete =>
      rw [choice] at result
      obtain ⟨u, saved, code, t, rest, done⟩ := result
      exact ⟨u, saved, code, t, steps.append rest, done⟩
  · have := arg.live.cursor
    cases empty : bs with
    | nil => rw [eof empty]; rw [empty] at input; exact input
    | cons b tail =>
      rw [empty] at pos size input
      simp only [List.length_cons, Nat.min_eq_left (Nat.succ_pos _)] at pos size
      refine { input with reader := ?_ }
      refine input.reader.after_read (dst := base v+31) (stop := base v+32) (k := 1) (by simp) (by omega)
        (by have := input.sep.program; omega) (by simp only [List.length_cons]; omega) ?_
      exact fun i rd slot => same i rd (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
