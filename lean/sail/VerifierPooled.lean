import VerifierEntry
import RegScript.RV.Verifier.Null
import RegScript.RV.Verifier.PooledEntry

/-! Pooled wrapper execution and return through the Sail handlers. -/
namespace RegScript.RV64.SailProof

open Verifier Verifier.Pooled

noncomputable section

variable {s : Cpu} {r : Registers} {m : RAM} {domain : Nat → Prop}

private theorem stack_reads (stack : Mapped domain 24 (frame r+24))
    (n a v : Nat) (member : Event.read n a v ∈ events r) : Mapped domain n a := by
  simp only [events, stores, List.mem_append, Spill.saves, restoreReads,
    Spill.loads, saved, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, reduceCtorEq, false_or, Event.read.injEq] at member
  rcases member with extra | error | saved
  · unfold clears at extra
    split at extra <;> simp at extra
  · unfold errorStore at error
    split at error <;> simp at error
  · intro p lo hi
    rcases saved with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
      exact stack p (by omega) (by omega)

/-- The only loads in this path are from the three saved words in the
stack frame. The host and item buffers need no backing here. -/
theorem pooled_null (entry : Ready s r (ptr 5)) (ram : Covers s m domain)
    (h : Missing r) (stack : Mapped domain 24 (frame r+24)) :
    ∃ t regs, Link.Runs text 21 s t ∧ Ready t regs (BitVec.ofNat 64 (r 1)) ∧
      Preserved r regs ∧ regs 10 = 0 ∧ Covers t (resetWorkspace (start m r) (r 10)) domain := by
  obtain ⟨ready, memory⟩ := drive_null h m 0
  have mapped := Link.Backed.of_reaches (null_trace h 0) (null_ram h m).1 (stack_reads stack)
  exact verifier_return entry ram mapped ready memory

theorem receipt_reads (r : Registers) (m : RAM) (ok : Nat)
    (stack : Mapped domain 44 (frame r+4))
    (n a v : Nat) (member : Event.read n a v ∈ commit r m ok) : Mapped domain n a := by
  intro p lo hi
  unfold commit at member
  split at member <;>
    simp only [copy, List.mem_append, restoreReads, Spill.loads, saved, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      Event.read.injEq] at member
  all_goals
    apply stack p <;> omega

/-- Start immediately after verify_input's internal return. The caller
supplies the saved stack words and the callee's ABI result. -/
theorem pooled_commit {u : Registers} (entry : Ready s u (ptr 21)) (ram : Covers s m domain)
    (h : Caller r) (dest : Destinations r) (savedWords : consistent (restoreReads r) m)
    (keep : Preserved (args r) u) (bit : u 10 = 0 ∨ u 10 = 1)
    (stack : Mapped domain 44 (frame r+4)) :
    ∃ t regs, Link.Runs text 23 s t ∧ Ready t regs (BitVec.ofNat 64 (r 1)) ∧
      Preserved r regs ∧ regs 10 = u 10 ∧ Covers t (updated r m (u 10)) domain := by
  obtain ⟨done, memory⟩ := drive_commit h dest savedWords keep bit 0
  have mapped := Link.Backed.of_reaches (commit_trace h (resumed keep) bit m 0)
    (commit_reads h dest savedWords _) (receipt_reads r m _ stack)
  exact verifier_return entry ram mapped done memory

private theorem after_stores {t : Trace} {p : Trace → Prop} {es : List Event}
    (pre : t.prefix es p) (storesOnly : ∀ n a v, Event.read n a v ∉ es) (m : RAM) :
    ∃ u, p u ∧ checkedDrive domain t m = checkedDrive domain u (applyStores es m) := by
  induction es generalizing t m with
  | nil =>
    rw [Trace.prefix] at pre
    exact ⟨t, pre, rfl⟩
  | cons e es ih =>
    cases e with
    | read n a v => exact False.elim (storesOnly n a v List.mem_cons_self)
    | write n a v =>
      cases t <;> simp only [Trace.prefix] at pre <;> try contradiction
      obtain ⟨rfl, rfl, rfl, tail⟩ := pre
      exact ih tail (fun n a v h => storesOnly n a v (List.mem_cons_of_mem _ h)) _

theorem pooled_enter (h : Call r) (m : RAM) (k : Nat) :
    ∃ n, k ≤ n ∧ checkedDrive domain (execute rv code (k+16) 5 r) m =
      checkedDrive domain (execute rv code n inputBase (args r)) (start m r) := by
  have noRead : ∀ n a v, Event.read n a v ∉ stores r := by
    intro n a v
    simp only [stores, List.mem_append, Spill.saves, saved, List.map_cons, List.map_nil,
      List.mem_cons, reduceCtorEq, false_or, List.not_mem_nil, or_false]
    unfold clears
    split <;> simp
  obtain ⟨_, ⟨n, room, rfl⟩, path⟩ :=
    after_stores (domain := domain) (setup h.toBounds (k+5)) noRead m
  rw [(stores_ram m r).2, show n = n-5+5 by omega, enter h.toBounds h.provided] at path
  exact ⟨n-5, by omega, path⟩

theorem failure_backed {fuel : Nat} {final : RAM} (h : Call r)
    (failed : Failure (checkedDrive domain) r m final fuel)
    (savedWords : consistent (restoreReads r) final)
    (stack : Mapped domain 44 (frame r+4)) :
    Link.Backed domain (execute rv code (fuel+39) 5 r) m := by
  obtain ⟨n, room, path⟩ := pooled_enter (domain := domain) h m (fuel+23)
  obtain ⟨u, j, keep, zero, spare, ret⟩ := resume_rejected (failed (n-fuel))
  have live := Link.Backed.of_reaches
    (commit_trace h.toCaller (resumed keep) (Or.inl zero) final (j-23))
    (commit_reads h.toCaller h.destinations savedWords _)
    (receipt_reads _ _ _ stack)
  have done := (drive_commit h.toCaller h.destinations savedWords keep
    (Or.inl zero) (j-23)).1
  rw [show j-23+23 = j by omega] at live done
  rw [show n-fuel+fuel = n by omega, ← path] at ret
  unfold checkedDrive at ret
  rw [if_pos live] at ret
  split at ret
  · assumption
  · rw [← ret] at done
    exact False.elim done

theorem pooled_reject (entry : Ready s r (ptr 5)) (ram : Covers s m domain)
    (h : Call r) (bad : invalid (args r) (initialized m r))
    (stack : Mapped domain 44 (frame r+4))
    (slot : needsAuth (args r) → Mapped domain 8 (r 11+24)) :
    ∃ t regs, Link.Runs text 58 s t ∧ Ready t regs (BitVec.ofNat 64 (r 1)) ∧
      Preserved r regs ∧ regs 10 = 0 ∧ Covers t (updated r (initialized m r) 0) domain := by
  obtain ⟨done, memory⟩ := drive_reject h bad 0
  have failed := argument_failure (handles (r := args r) slot) h bad
  exact verifier_return entry ram (failure_backed h failed (h.stack_saved m) stack) done memory

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
