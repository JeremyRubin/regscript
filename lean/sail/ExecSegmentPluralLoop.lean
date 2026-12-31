import ExecSegmentPluralEmit

/-! Copy an arbitrary nonempty suffix. The count has already been
  reduced, so the loop uses the original row and the current slot bytes. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {route : Route} {ret : Nat} {domain : Nat → Prop} {valid : Nat → Nat → Prop} {s : Cpu}
  {v w t u : Registers} {m a z : RAM} {text : List Nat}
  {start pc fuel p pool lengths arena i n k f j first : Nat}
  {b : ReleaseDirectory.Bank} {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {sel : UInt8} {xs : Bytes} {values : List Bytes}

private theorem Descriptors.cons
    (above : base v+16 ≤ v 12)
    (tail : Descriptors domain z (v 12+16*(j+1)) values valid)
    (writes : SpanWrites v (j+1) n z a)
    (ptr : readLE a 8 (v 12+16*j) = p)
    (len : readLE a 8 (v 12+16*j+8) = xs.length)
    (source : SourceOp.Borrow domain z p xs) (bound : xs.length ≤ 520)
    (ok : valid p xs.length) :
    Descriptors domain z (v 12+16*j) (xs::values) valid := by
  intro d bs elt
  cases d with
  | zero =>
    have eq : xs = bs := Option.some.inj elt
    subst bs
    refine ⟨p, ?_, ?_, source, bound, ok⟩
    · exact (read_same _ _ (fun r lo hi => writes r (by omega) (by omega))).trans ptr
    exact (read_same _ _ (fun r lo hi => writes r (by omega) (by omega))).trans len
  | succ d =>
    rw [show v 12+16*j+16*(d+1) = v 12+16*(j+1)+16*d by omega]
    exact tail d bs elt

theorem PluralCode.copy (code : PluralCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+38) w a)
    (c : Cursor route domain v w pc ret a i n pool lengths b first f j false)
    (input : PluralInput domain v m pool lengths arena banks valid)
    (writes : PluralWrites v pool 0 64 a m)
    (row : FirstRow domain v m pool lengths arena bank b first valid)
    (items : ∀ d xs, values[d]? = some xs → bank.values[f+d]? = some xs)
    (more : values ≠ []) (total : j+values.length = n) (limit : n ≤ 64) :
    ∃ fuel t z, Nested route domain v t pc ret z i n ∧ SpanWrites v j n z a ∧
      Descriptors domain z (v 12+16*j) values valid ∧
      Link.AtPC text domain s fuel (start+76) t z := by
  induction values generalizing w fuel a f j with
  | nil => exact (more rfl).elim
  | cons xs tail ih =>
    have item : bank.values[f]? = some xs := items 0 xs rfl
    have live := (List.getElem?_eq_some_iff.mp item).choose
    have := row.data.countBound
    have := row.data.cursor
    have := row.data.small
    rw [List.length_cons] at total
    have above : base v+16 ≤ v 12 := by have := input.above; have := c.stack.top; omega
    obtain ⟨_, _, found, ptr, len, atOut⟩ := code.lookup image hit c input writes row item (by omega)
    have room := (row.values writes f xs item).1.span.1.room
    obtain ⟨t, z, current, changed, out, size, step⟩ :=
      code.advance image atOut found input ptr len room (by omega) (by omega) limit
    have safe := changed.stable (by omega) writes
    by_cases done : j+1 = n
    · rw [if_pos done] at step
      have empty : tail = [] := List.length_eq_zero_iff.mp (by omega)
      subst tail
      obtain ⟨value, short, validPtr⟩ := row.values safe f xs item
      refine ⟨_, _, z, by rw [← done]; exact current.toNested, by rw [← done]; exact changed, ?_, step⟩
      exact Descriptors.cons (n := n) above (by intro d bs h; simp at h) (fun _ _ _ => rfl)
        out size value.span.1 short validPtr
    rw [if_neg done] at step
    have nextItems (d : Nat) (ys : Bytes) (eq : tail[d]? = some ys) :
        bank.values[f+1+d]? = some ys := by
      rw [show f+1+d = f+(d+1) by omega]
      exact items (d+1) ys eq
    have ne : tail ≠ [] := by intro eq; rw [eq, List.length_nil] at total; omega
    obtain ⟨_, _, last, finished, later, rest, next⟩ :=
      ih step current safe nextItems ne (by omega)
    have changedAll : SpanWrites v j n last a := fun r away other =>
      (later r (by omega) other).trans (changed r (by omega) other)
    obtain ⟨value, short, validPtr⟩ := row.values (changedAll.stable limit writes) f xs item
    exact ⟨_, _, last, finished, changedAll,
      rest.cons above later out size value.span.1 short validPtr, next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
