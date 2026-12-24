import RegScript.RV.Verifier.Restore

/-! Reject a null balance pointer before inspecting the witness or host. -/
namespace RegScript.RV64

theorem Trace.prefix_then {t : Trace} {events : List Event} {p q : Trace → Prop}
    (pre : t.prefix events p) (post : ∀ u, p u → q u) : t.prefix events q := by
  induction events generalizing t with
  | nil => rw [Trace.prefix] at *; exact post _ pre
  | cons e es ih =>
    cases e <;> cases t <;> simp only [Trace.prefix] at pre ⊢ <;> try contradiction
    all_goals exact ⟨pre.1, pre.2.1, pre.2.2.1, ih pre.2.2.2⟩

namespace Verifier.Pooled

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def errorStore (r : Registers) : List Event :=
  if r 10 = 0 then [] else [.write 4 (r 10 + 4048) 0]

def events (r : Registers) := stores r ++ (errorStore r ++ restoreReads r)

structure Missing (r : Registers) : Prop extends Caller r where
  null : r 15 = 0
  roomForError : r 10 + 4052 ≤ 2^64
  error : separate r (r 10) 4052

variable {r : Registers}

private theorem onNull (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+4) 39 s =
      if s 10 = 0 then execute a code (k+3) 43 s else
      let t := put (put s 12 (a.plus (s 10) 2047)) 10 (a.plus 0 0)
      .write 4 (a.plus (t 12) 2001) (a.low 0) (execute a code k 43 t) := by rfl

private theorem reject (h : Missing r) (k : Nat) :
    (execute rv code (k+5+4) 39 (pushed r)).reaches
      (errorStore r ++ restoreReads r) (Returned r 0) := by
  have keep : stable r (pushed r) := by
    intro j _ _ sp fp _
    simp [pushed, put, sp, fp]
  rw [onNull, errorStore]
  by_cases nil : r 10 = 0
  · rw [if_pos nil, if_pos (show pushed r 10 = 0 from nil)]
    have done := restore h.toCaller rfl keep (k+3)
    rw [show pushed r 10 = 0 from nil] at done
    exact done
  rw [if_neg nil, if_neg (show pushed r 10 ≠ 0 from nil)]
  have addr : rv.plus (rv.plus (r 10) 2047) 2001 = r 10 + 4048 := by
    change ((r 10 + 2047) % 2^64 + 2001) % 2^64 = _
    have := h.roomForError
    omega
  let t := put (put (pushed r) 12 (rv.plus (r 10) 2047)) 10 (rv.plus 0 0)
  have stable' : stable r t := by
    intro j vol ra sp fp s1
    have dest : j ≠ 10 := by intro e; subst j; contradiction
    have temp : j ≠ 12 := by intro e; subst j; contradiction
    simp [t, put, dest, temp, keep j vol ra sp fp s1]
  exact ⟨rfl, addr, rfl, restore (s := t) h.toCaller rfl stable' k⟩

theorem null_trace (h : Missing r) (k : Nat) :
    (execute rv code (k+21) 5 r).reaches (events r) (Returned r 0) := by
  apply Trace.prefix_reaches
  apply Trace.prefix_then (setup h.toBounds (k+10))
  rintro _ ⟨n, spare, rfl⟩
  rw [show n = n-10+5+5 by omega, skip h.null]
  exact reject h (n-10)

theorem null_ram (h : Missing r) (m : RAM) :
    consistent (events r) m ∧ applyStores (events r) m = resetWorkspace (start m r) (r 10) := by
  obtain ⟨valid, state⟩ := stores_ram m r
  have store : consistent (errorStore r) (start m r) ∧
      applyStores (errorStore r) (start m r) = resetWorkspace (start m r) (r 10) := by
    unfold errorStore resetWorkspace
    split <;> exact ⟨trivial, rfl⟩
  rw [events, consistent_append, stores_append, state, consistent_append, stores_append, store.2]
  refine ⟨⟨valid, store.1, h.toCaller.restore m _ ?_⟩, rfl⟩
  intro p lo hi
  have cleared := clear_intact (applyStores (Spill.saves r (frame r) saved) m)
    h.receipt p lo hi
  unfold resetWorkspace
  split
  · exact cleared
  have away := h.error
  unfold separate at away
  rw [store_outside _ _ _ _ _ (by omega)]
  exact cleared

theorem drive_null (h : Missing r) (m : RAM) (k : Nat) :
    let out := (execute rv code (k+21) 5 r).drive m
    Returned r 0 out.1 ∧ out.2 = resetWorkspace (start m r) (r 10) := by
  obtain ⟨ok, state⟩ := null_ram h m
  obtain ⟨done, memory⟩ := reaches_drive (null_trace h k) ok
  exact ⟨done, memory.trans state⟩

end Verifier.Pooled
end RegScript.RV64
